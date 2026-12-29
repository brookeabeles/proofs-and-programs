// Pure finite-precision attempts for a stateless top-k then top-p sampler.
// Precision r is doubled by the caller on an empty plan. All inputs are
// immutable values. No reference types, ambient randomness or heap reads.
// Arithmetic correctness of the enclosures is proved in the companion note.
module Sampler {
  type Pos = x:nat | x>0 witness 1
  datatype Box = I(lo:int, hi:int)

  function Pow2(r:nat, acc:Pos): Pos
    decreases r
  { if r==0 then acc else Pow2(r-1,acc*2) }

  // Bound q exp(-a/b). After i steps N/D is the Taylor sum at +a/b
  // and L/D is its last term. The geometric remainder is below L/D.
  function Taylor(a:nat,b:Pos,q:Pos,i:nat,left:nat,N:Pos,D:Pos,L:nat): Box
    decreases left
  {
    if left==0 then I(q*D/(N+L),(q*D+N-1)/N)
    else
      var u:Pos := (i+1)*b;
      Taylor(a,b,q,i+1,left-1,N*u+L*a,D*u,L*a)
  }
  function Weight(a:nat,b:Pos,q:Pos,r:Pos): Box
  {
    if a==0 then I(q,q)
    else if a>=r*b then I(0,1)
    else Taylor(a,b,q,0,6*r,1,1,1)
  }
  // Lower bound for q log((1+t)/(1-t)) with t=a/b in [0,1/3].
  function Series(a:nat,b:Pos,q:Pos,left:nat,j:Pos,u:nat,v:Pos,acc:nat): nat
    decreases left
  {
    if left==0 || u==0 then acc
    else Series(a,b,q,left-1,j+2,u*a*a,v*b*b,acc+(2*q*u)/(v*j))
  }
  function LogLoop(x:Pos,r:Pos,q:Pos,h:nat,y:Pos): Box
    requires y<=x
    decreases x-y
  {
    if 2*y<=x then LogLoop(x,r,q,h+1,2*y)
    else
      var lo := h*Series(1,3,q,r,1,1,3,0)+Series(x-y,x+y,q,r,1,x-y,x+y,0);
      I(lo,lo+(h+1)*(r+1))
  }
  function Key(x:int,b:Pos,c:nat,r:Pos,q:Pos): Box
  {
    if c==0 then I(0-q*x,0-q*x)
    else
      var hi := LogLoop(c+1,r,q,0,1);
      var lo := LogLoop(c,r,q,0,1);
      I(b*((c+1)*hi.lo-c*lo.hi)-q*x,b*((c+1)*hi.hi-c*lo.lo)-q*x)
  }
  function MaxScore(x:seq<int>,i:nat,m:int): int
    decreases |x|-i
  {
    if i>=|x| then m
    else MaxScore(x,i+1,if x[i]>m then x[i] else m)
  }
  function Rank(x:seq<int>,i:nat,j:nat,acc:nat): nat
    requires i<|x|
    decreases |x|-j
  {
    if j>=|x| then acc
    else Rank(x,i,j+1,acc+(if x[j]>x[i] || (x[j]==x[i] && j<i) then 1 else 0))
  }
  function Mass(w:seq<Box>,ranks:seq<nat>,k:nat,i:nat,l:int,u:int): Box
    requires |w|==|ranks|
    decreases |w|-i
  {
    if i>=|w| then I(l,u)
    else if ranks[i]<k then Mass(w,ranks,k,i+1,l+w[i].lo,u+w[i].hi)
    else Mass(w,ranks,k,i+1,l,u)
  }
  // 0 excluded, 1 kept, 2 undecided
  function Mark(w:seq<Box>,ranks:seq<nat>,k:nat,a:Pos,b:Pos,total:Box,i:nat): nat
    requires i<|w|==|ranks|
  {
    if ranks[i]>=k then 0
    else if a==b then 1
    else
      var prev := Mass(w,ranks,ranks[i],0,0,0);
      if b*prev.hi<a*total.lo then 1
      else if b*prev.lo>=a*total.hi then 0
      else 2
  }
  function Stats(mask:seq<nat>,w:seq<Box>,i:nat,n:nat,u:int): (nat,int)
    requires |mask|==|w|
    decreases |w|-i
  {
    if i>=|w| then (n,u)
    else if mask[i]==1 then Stats(mask,w,i+1,n+1,u+w[i].hi)
    else Stats(mask,w,i+1,n,u)
  }

  // Compare the next marginal costs. Return |x|+1 on ambiguity.
  function Better(x:seq<int>,b:Pos,c:seq<nat>,r:Pos,q:Pos,i:nat,j:nat): nat
    requires i<|x|==|c| && j<|x|
  {
    if x[i]==x[j] then
      (if c[i]<c[j] || (c[i]==c[j] && i<j) then i else j)
    else if c[i]==c[j] then (if x[i]>x[j] then i else j)
    else
      var a := Key(x[i],b,c[i],r,q);
      var z := Key(x[j],b,c[j],r,q);
      if a.hi<z.lo then i else if z.hi<a.lo then j else |x|+1
  }
  function Winner(x:seq<int>,b:Pos,c:seq<nat>,mask:seq<nat>,r:Pos,q:Pos,
                  i:nat,j:nat): nat
    requires |x|==|c|==|mask|
    decreases |x|-i
  {
    if i>=|x| || j>|x| then j
    else Winner(x,b,c,mask,r,q,i+1,
      if mask[i]!=1 then j else if j==|x| then i else Better(x,b,c,r,q,i,j))
  }
  function Total(c:seq<nat>,i:nat,acc:nat): nat
    decreases |c|-i
  {
    if i>=|c| then acc else Total(c,i+1,acc+c[i])
  }
  function Fill(x:seq<int>,b:Pos,c:seq<nat>,mask:seq<nat>,r:Pos,q:Pos,left:nat): seq<nat>
    requires |x|==|c|==|mask|
    decreases left
  {
    if left==0 then c
    else
      var j := Winner(x,b,c,mask,r,q,0,|x|);
      if j>=|x| then [] else Fill(x,b,c[j:=c[j]+1],mask,r,q,left-1)
  }

  function FloorGrant(M:nat,n:nat,mark:nat,l:int,u:int): nat
  {
    if M>n && mark==1 && l>0 && u>0 then ((M-n)*l)/u else 0
  }
  // x[i]/scale is the scaled logit (logit divided by temperature).
  // a/b is the nucleus threshold. M is the number of uniform seeds.
  function {:isolate_assertions} Plan(x:seq<int>,scale:Pos,k:Pos,a:Pos,b:Pos,M:Pos,r:Pos): seq<nat>
    requires k<=|x| && a<=b
    ensures |Plan(x,scale,k,a,b,M,r)|==0 ||
      (|Plan(x,scale,k,a,b,M,r)|==|x| && Total(Plan(x,scale,k,a,b,M,r),0,0)==M)
  {
    var q := Pow2(r,1);
    var top := MaxScore(x,0,x[0]);
    var ranks := seq(|x|, i requires 0<=i<|x| => Rank(x,i,0,0));
    var w := seq(|x|, i requires 0<=i<|x| => Weight(if x[i]<=top then top-x[i] else 0,scale,q,r));
    var z := Mass(w,ranks,k,0,0,0);
    var mask := seq(|x|,i requires 0<=i<|x| => Mark(w,ranks,k,a,b,z,i));
    var stats := Stats(mask,w,0,0,0);
    var n := stats.0;
    var u := stats.1;
    if 2 in mask || u<=0 || n==0 then []
    else
      var c:seq<nat> := seq(|x|,i requires 0<=i<|x| =>
        FloorGrant(M,n,mask[i],w[i].lo,u));
      var s := Total(c,0,0);
      if s>M then [] else
        var out := Fill(x,scale,c,mask,r,q,M-s);
        if |out|==|x| && Total(out,0,0)==M then out else []
  }
  // An exact preimage proof for all ticket vectors, including zero entries.
  lemma TotalShift(c:seq<nat>,i:nat,a:nat)
    ensures Total(c,i,a)==a+Total(c,i,0)
    decreases |c|-i
  {
    if i<|c| {
      TotalShift(c,i+1,a+c[i]);
      TotalShift(c,i+1,c[i]);
    }
  }
  lemma Step(c:seq<nat>,i:nat)
    requires i<|c|
    ensures Total(c,i,0)==c[i]+Total(c,i+1,0)
  {
    TotalShift(c,i+1,c[i]);
  }
  function Draw(c:seq<nat>,i:nat,u:nat): nat
    decreases |c|-i
  {
    if i>=|c| || u<c[i] then i else Draw(c,i+1,u-c[i])
  }
  lemma Hits(c:seq<nat>,i:nat,u:nat)
    requires u<Total(c,i,0)
    ensures i<=Draw(c,i,u)<|c|
    decreases |c|-i
  {
    if i<|c| && u>=c[i] {
      Step(c,i);
      Hits(c,i+1,u-c[i]);
    }
  }
  lemma SuffixBound(c:seq<nat>,i:nat,j:nat)
    requires i<=j<=|c|
    ensures Total(c,i,0)>=Total(c,j,0)
    decreases j-i
  {
    if i<j {
      Step(c,i);
      SuffixBound(c,i+1,j);
    }
  }
  lemma Preimage(c:seq<nat>,i:nat,u:nat,j:nat)
    requires i<=j<|c| && u<Total(c,i,0)
    ensures (Draw(c,i,u)==j) <==>
      (Total(c,i,0) <= u+Total(c,j,0) && u+Total(c,j+1,0)<Total(c,i,0))
    decreases j-i
  {
    Step(c,i);
    if i==j {
      if u>=c[i] { Hits(c,i+1,u-c[i]); }
    } else if u<c[i] {
      SuffixBound(c,i+1,j);
    } else {
      Preimage(c,i+1,u-c[i],j);
    }
  }
  lemma TicketLaw(c:seq<nat>,u:nat,j:nat)
    requires u<Total(c,0,0) && j<|c|
    ensures Draw(c,0,u)<|c|
    ensures Total(c,j,0)<=Total(c,0,0)
    ensures Total(c,j,0)==Total(c,j+1,0)+c[j]
    ensures (Draw(c,0,u)==j) <==>
     (Total(c,0,0)-Total(c,j,0)<=u<Total(c,0,0)-Total(c,j,0)+c[j])
  {
    Hits(c,0,u);
    SuffixBound(c,0,j);
    Step(c,j);
    Preimage(c,0,u,j);
  }
  // Function read-sets are explicit proof obligations, at arbitrary inputs.
  lemma NoAmbientReads(x:seq<int>,scale:Pos,k:Pos,a:Pos,b:Pos,M:Pos,r:Pos,
                       c:seq<nat>,u:nat)
    requires k<=|x| && a<=b
    ensures Plan.reads(x,scale,k,a,b,M,r)=={}
    ensures Draw.reads(c,0,u)=={}
  {}
  lemma PlannedLaw(x:seq<int>,scale:Pos,k:Pos,a:Pos,b:Pos,M:Pos,r:Pos,
                   c:seq<nat>,u:nat,j:nat)
    requires k<=|x| && a<=b
    requires c==Plan(x,scale,k,a,b,M,r) && |c|>0
    requires u<M && j<|x|
    ensures |c|==|x| && Total(c,0,0)==M
    ensures Draw(c,0,u)<|x| && Total(c,j,0)<=M
    ensures Total(c,j,0)==c[j]+Total(c,j+1,0)
    ensures (Draw(c,0,u)==j) <==> (M-Total(c,j,0)<=u<M-Total(c,j,0)+c[j])
  {
    TicketLaw(c,u,j);
  }
}
