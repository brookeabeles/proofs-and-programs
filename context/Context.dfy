// Priority order is 0 (highest) to k-1. All intervals are half-open.
// With hold=true the outputs are disjoint slot counts. Otherwise they
// count real tokens, passing unused reservation only to later sections.
module Context {
  function Min(x:nat, y:nat): nat { if x < y then x else y }
  function Target(hold:bool, d:nat, r:nat): nat {
    if hold && d < r then r else d
  }
  ghost function Sum(v:seq<nat>, t:nat): nat
    requires t <= |v|
    decreases t
  {
    if t == 0 then 0 else Sum(v,t-1) + v[t-1]
  }
  lemma EqualSum(a:seq<nat>, b:seq<nat>, t:nat)
    requires t <= |a| && t <= |b| && a[..t] == b[..t]
    ensures Sum(a,t) == Sum(b,t)
    decreases t
  {
    if t > 0 {
      assert a[..t][..t-1] == a[..t-1];
      assert b[..t][..t-1] == b[..t-1];
      assert a[t-1] == a[..t][t-1] == b[..t][t-1] == b[t-1];
      EqualSum(a,b,t-1);
    }
  }
  // s is the budget left after funding all reservations.
  ghost function Best(s:nat, r:seq<nat>, d:seq<nat>, hold:bool, t:nat): nat
    requires |d| == |r| && t <= |d|
    decreases t
  {
    if t == 0 then 0 else
    Min(s + Sum(r,t), Best(s,r,d,hold,t-1) + Target(hold,d[t-1],r[t-1]))
  }
  ghost predicate Implements(s:nat,r:seq<nat>,d:seq<nat>,hold:bool,a:seq<nat>) {
    |a| <= |d| == |r| &&
    (forall t:nat :: t <= |a| ==> Sum(a,t) == Best(s,r,d,hold,t))
  }
  // This is the compiled entry point. Recompute neither prefix sums nor
  // Best at runtime. Clients validate natural numbers, lengths and budget.
  method Allocate(n:nat, r:seq<nat>, d:seq<nat>, hold:bool) returns (a:seq<nat>)
    requires |r| == |d| && Sum(r,|r|) <= n
    ensures |a| == |r| && Sum(a,|a|) <= n
    ensures Implements(n-Sum(r,|r|),r,d,hold,a)
    ensures forall j:nat :: j < |a| ==>
      (if hold then r[j] <= a[j] <= Target(true,d[j],r[j])
       else Min(r[j],d[j]) <= a[j] <= d[j])
    ensures forall j:nat :: j < |a| ==> Min(a[j],d[j]) >= Min(r[j],d[j])
  {
    var i:nat := 0;
    var total:nat := 0;
    while i < |r|
      invariant i <= |r| && total == Sum(r,i)
    {
      total := total + r[i];
      i := i + 1;
    }
    var free:nat := n-total;
    a := [];
    i := 0;
    while i < |r|
      invariant i == |a| <= |r|
      invariant free + Sum(a,i) == n-total + Sum(r,i)
      invariant Implements(n-total,r,d,hold,a)
      invariant forall j:nat :: j < |a| ==>
        (if hold then r[j] <= a[j] <= Target(true,d[j],r[j])
         else Min(r[j],d[j]) <= a[j] <= d[j])
    {
      var grant := Min(free+r[i],Target(hold,d[i],r[i]));
      var next := a + [grant];
      assert next[..i] == a;
      EqualSum(next,a,i);
      assert Sum(next,i+1) == Sum(a,i)+grant;
      assert Sum(next,i+1) == Best(n-total,r,d,hold,i+1);
      forall t:nat | t <= i
        ensures Sum(next,t) == Best(n-total,r,d,hold,t)
      {
        assert next[..t] == a[..t];
        EqualSum(next,a,t);
      }
      free := free + r[i] - grant;
      a := next;
      i := i+1;
    }
  }

  lemma SameBest(s:nat,r:seq<nat>,d:seq<nat>,e:seq<nat>,hold:bool,t:nat)
    requires t <= |r| == |d| == |e| && d[..t] == e[..t]
    ensures Best(s,r,d,hold,t) == Best(s,r,e,hold,t)
    decreases t
  {
    if t > 0 {
      assert d[..t][t-1] == d[t-1] && e[..t][t-1] == e[t-1];
      assert d[..t][..t-1] == d[..t-1] && e[..t][..t-1] == e[..t-1];
      SameBest(s,r,d,e,hold,t-1);
    }
  }
  // Any change to a suffix, even if some requests shrink.
  lemma PrefixStable(s:nat,r:seq<nat>,d:seq<nat>,e:seq<nat>,hold:bool,
                     a:seq<nat>,b:seq<nat>,t:nat)
    requires Implements(s,r,d,hold,a) && Implements(s,r,e,hold,b)
    requires t <= |a| && t <= |b| && d[..t] == e[..t]
    ensures a[..t] == b[..t]
    ensures forall j:nat :: j < t ==> Min(a[j],d[j]) == Min(b[j],e[j])
  {
    forall j:nat | j < t
      ensures a[j] == b[j] && d[j] == e[j]
    {
      assert d[..t][j] == d[j] && e[..t][j] == e[j];
      assert d[..t][..j] == d[..j] && e[..t][..j] == e[..j];
      assert d[..t][..j+1] == d[..j+1] && e[..t][..j+1] == e[..j+1];
      SameBest(s,r,d,e,hold,j);
      SameBest(s,r,d,e,hold,j+1);
      assert Sum(a,j+1) == Sum(a,j)+a[j];
      assert Sum(b,j+1) == Sum(b,j)+b[j];
    }
    assert a[..t] == b[..t];
  }
  // Policies can inspect the entire vector. The constraints only require
  // one-sided protection against increasing a single lower request.
  type Policy = seq<nat> -> seq<nat>

  ghost predicate Legal(s:nat,r:seq<nat>,P:Policy) {
    forall d:seq<nat> :: |d| == |r| ==>
      |P(d)| == |r| &&
      Sum(P(d),|r|) <= s + Sum(r,|r|) &&
      (forall j:nat :: j < |r| ==> Min(d[j],r[j]) <= P(d)[j] <= d[j])
  }
  ghost predicate Protects(r:seq<nat>,P:Policy) {
    forall d:seq<nat>, j:nat, z:nat {:trigger P(d[j:=z])} ::
      |d| == |r| && j < |d| && d[j] <= z ==>
      (forall i:nat :: i < j && i < |P(d)| && i < |P(d[j:=z])|
        ==> P(d)[i] <= P(d[j:=z])[i])
  }

  lemma OrderedSum(a:seq<nat>, b:seq<nat>, t:nat)
    requires t <= |a| && t <= |b|
    requires forall i:nat :: i < t ==> a[i] <= b[i]
    ensures Sum(a,t) <= Sum(b,t)
    decreases t
  {
    if t > 0 {
      OrderedSum(a,b,t-1);
      assert a[t-1] <= b[t-1];
    }
  }

  lemma Cut(s:nat,r:seq<nat>,P:Policy,d:seq<nat>,t:nat)
    requires Legal(s,r,P) && Protects(r,P)
    requires t <= |d| == |r|
    ensures |P(d)| == |r| && Sum(P(d),t) <= s + Sum(r,t)
    decreases |r| - t
  {
    assert |P(d)| == |r|;
    if t < |r| {
      var z := Target(true,d[t],r[t]);
      var e := d[t:=z];
      Cut(s,r,P,e,t+1);
      assert |P(e)| == |r|;
      assert P(e)[t] >= Min(e[t],r[t]) == r[t];
      assert forall i:nat :: i < t ==> P(d)[i] <= P(e)[i];
      OrderedSum(P(d),P(e),t);
      assert Sum(P(e),t+1) == Sum(P(e),t)+P(e)[t];
    }
  }

  lemma UpperBound(s:nat,r:seq<nat>,P:Policy,d:seq<nat>,t:nat)
    requires Legal(s,r,P) && Protects(r,P)
    requires t <= |d| == |r|
    ensures |P(d)| == |r| && Sum(P(d),t) <= Best(s,r,d,false,t)
    decreases t
  {
    Cut(s,r,P,d,t);
    if t > 0 {
      UpperBound(s,r,P,d,t-1);
      assert P(d)[t-1] <= d[t-1];
      assert Sum(P(d),t) == Sum(P(d),t-1) + P(d)[t-1];
    }
  }

  // Compare the actual output of Allocate(...,false) to any admissible
  // whole-input policy, simultaneously at all prefix lengths.
  lemma PrefixOptimal(s:nat,r:seq<nat>,P:Policy,d:seq<nat>,a:seq<nat>)
    requires Legal(s,r,P) && Protects(r,P)
    requires Implements(s,r,d,false,a) && |a| == |r|
    ensures |P(d)| == |a| &&
      (forall t:nat :: t <= |a| ==> Sum(P(d),t) <= Sum(a,t))
  {
    assert |P(d)| == |a|;
    forall t:nat | t <= |a|
      ensures Sum(P(d),t) <= Sum(a,t)
    {
      UpperBound(s,r,P,d,t);
    }
  }
}
