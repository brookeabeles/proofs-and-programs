// Supporting lemmas for the extension in the note. Independent of Context.dfy.
// A larger suffix is represented by a larger vector of unused floors. Zero
// the coordinates outside a suffix. A capital letter denotes a set of indices.
// Minimizers are hypotheses, not oracles used by executable code.
module Bounds {
  type F = set<nat> -> nat
  ghost opaque predicate Submod(f:F) {
    forall A:set<nat>, B:set<nat> {:trigger f(A),f(B)} ::
      f(A+B) + f(A*B) <= f(A)+f(B)
  }
  ghost function W(x:seq<nat>, A:set<nat>, t:nat): nat
    requires t <= |x|
    decreases t
  {
    if t == 0 then 0 else W(x,A,t-1) + (if t-1 in A then 0 else x[t-1])
  }
  ghost function Cost(f:F,x:seq<nat>,A:set<nat>): int {
    f(A)+W(x,A,|x|)
  }
  ghost opaque predicate Minimizes(f:F,x:seq<nat>,A:set<nat>) {
    forall T:set<nat> :: Cost(f,x,A) <= Cost(f,x,T)
  }
  lemma UseSubmod(f:F,A:set<nat>,B:set<nat>)
    requires Submod(f)
    ensures f(A+B)+f(A*B) <= f(A)+f(B)
  {
    reveal Submod();
  }
  lemma UseMin(f:F,x:seq<nat>,A:set<nat>,T:set<nat>)
    requires Minimizes(f,x,A)
    ensures Cost(f,x,A) <= Cost(f,x,T)
  {
    reveal Minimizes();
  }
  ghost predicate Nested(x:seq<nat>,xp:seq<nat>,y:seq<nat>,yp:seq<nat>) {
    |x| == |xp| == |y| == |yp| &&
    (forall j:nat :: j < |x| ==>
      x[j] >= y[j] && x[j] >= xp[j] && y[j] >= yp[j] &&
      x[j]-xp[j] == y[j]-yp[j])
  }
  // x and xp are before/after on the larger suffix. y and yp are
  // before/after on the smaller suffix. Both see the same perturbation.
  lemma ModularTerms(x:seq<nat>,xp:seq<nat>,y:seq<nat>,yp:seq<nat>,
                     A:set<nat>,B:set<nat>,t:nat)
    requires Nested(x,xp,y,yp) && t <= |x|
    ensures W(x,A+B,t) + W(yp,A*B,t) <= W(xp,A,t) + W(y,B,t)
    decreases t
  {
    if t > 0 {
      ModularTerms(x,xp,y,yp,A,B,t-1);
      var j := t-1;
      assert x[j]-xp[j] == y[j]-yp[j];
      assert yp[j] <= xp[j] && yp[j] <= y[j];
      assert (j in A+B) == (j in A || j in B);
      assert (j in A*B) == (j in A && j in B);
    }
  }
  lemma Uncross(f:F,x:seq<nat>,xp:seq<nat>,y:seq<nat>,yp:seq<nat>,
                X:set<nat>, A:set<nat>, B:set<nat>, Yp:set<nat>)
    requires Submod(f) && Nested(x,xp,y,yp)
    requires Minimizes(f,x,X) && Minimizes(f,xp,A)
    requires Minimizes(f,y,B) && Minimizes(f,yp,Yp)
    ensures Cost(f,x,X)-Cost(f,xp,A) <= Cost(f,y,B)-Cost(f,yp,Yp)
  {
    ModularTerms(x,xp,y,yp,A,B,|x|);
    UseSubmod(f,A,B);
    UseMin(f,x,X,A+B);
    UseMin(f,yp,Yp,A*B);
  }

  lemma CoverWeights(x:seq<nat>,xp:seq<nat>,C:set<nat>,A:set<nat>,t:nat)
    requires t <= |x| == |xp|
    requires forall j:nat :: j < |x| ==> xp[j] <= x[j] && (j !in C ==> xp[j]==x[j])
    ensures W(x,A+C,t) <= W(xp,A,t) <= W(x,A,t)
    decreases t
  {
    if t>0 {
      CoverWeights(x,xp,C,A,t-1);
      assert xp[t-1] <= x[t-1];
      assert t-1 !in C ==> xp[t-1]==x[t-1];
    }
  }
  lemma DropBound(f:F,x:seq<nat>,xp:seq<nat>,C:set<nat>,X:set<nat>,A:set<nat>)
    requires Submod(f) && |x| == |xp|
    requires Minimizes(f,x,X) && Minimizes(f,xp,A)
    requires forall j:nat :: j < |x| ==> xp[j] <= x[j] && (j !in C ==> xp[j]==x[j])
    ensures 0 <= Cost(f,x,X)-Cost(f,xp,A) <= f(C)
  {
    CoverWeights(x,xp,C,A,|x|);
    CoverWeights(x,xp,C,X,|x|);
    UseMin(f,xp,A,X);
    UseMin(f,x,X,A+C);
    UseSubmod(f,A,C);
  }

  // A cap drop that increases toward the cut cannot make an earlier
  // section gain. Hence signed prefix loss equals total positive loss.
  ghost function Low(p:int,q:int): int { if p < q then p else q }
  ghost function G(d:seq<nat>,b:seq<nat>,t:nat): int
    requires t <= |d| == |b|
    decreases t
  {
    if t==0 then 0 else Low(b[t-1],G(d,b,t-1)+d[t-1])
  }
  ghost function Loss(d:seq<nat>,b:seq<nat>,bp:seq<nat>,t:nat): int
    requires t <= |d| == |b| == |bp|
    decreases t
  {
    if t==0 then 0 else
      var change := (G(d,b,t)-G(d,b,t-1))-(G(d,bp,t)-G(d,bp,t-1));
      Loss(d,b,bp,t-1) + (if change>0 then change else 0)
  }
  lemma Transfer(d:seq<nat>,b:seq<nat>,bp:seq<nat>,t:nat,budget:nat)
    requires t <= |d| == |b| == |bp|
    requires forall j:nat :: j < t ==> 0 <= (b[j] as int)-bp[j] <= budget
    requires forall j:nat :: 0 < j < t ==> (b[j-1] as int)-bp[j-1] <= (b[j] as int)-bp[j]
    ensures Loss(d,b,bp,t) == G(d,b,t)-G(d,bp,t)
    ensures 0 <= Loss(d,b,bp,t) <= budget
    ensures t>0 ==> Loss(d,b,bp,t) <= b[t-1]-bp[t-1]
    decreases t
  {
    if t>0 {
      Transfer(d,b,bp,t-1,budget);
      assert 0 <= b[t-1]-bp[t-1] <= budget;
      if t>1 { assert b[t-2]-bp[t-2] <= b[t-1]-bp[t-1]; }
      assert G(d,b,t-1)-G(d,bp,t-1) <= b[t-1]-bp[t-1];
      assert G(d,b,t-1)-G(d,bp,t-1) <= G(d,b,t)-G(d,bp,t) <= b[t-1]-bp[t-1];
    }
  }

  // Three cuts. dp,dq,ds are the drops of the prefix optima.
  // The three block losses before clipping are dp, dq-dp, ds-dq.
  ghost function Pos(x:int):int { if x > 0 then x else 0 }
  lemma Obstruction(dp:int,dq:int,ds:int)
    requires dp > dq
    ensures Pos(dp)+Pos(dq-dp)+Pos(ds-dq) >= ds+(dp-dq) > ds
  {}

  // For the shared prefix, x[i] and xp[i] are the two vectors of deficits
  // zeroed outside suffix i. The constant part of each cap cancels.
  // This lemma assembles the comparison across *all* cuts of the prefix.
  lemma BudgetLaw(d:seq<nat>,b:seq<nat>,bp:seq<nat>,f:F,C:set<nat>,
                  x:seq<seq<nat>>,xp:seq<seq<nat>>,
                  T:seq<set<nat>>,Tp:seq<set<nat>>)
    requires Submod(f)
    requires |d| == |b| == |bp| == |x| == |xp| == |T| == |Tp|
    requires forall i:nat :: i < |d| ==>
      |x[i]| == |xp[i]| &&
      (forall j:nat :: j < |x[i]| ==> (xp[i][j] <= x[i][j] &&
        (j !in C ==> xp[i][j] == x[i][j])))
    requires forall i:nat :: 0 < i < |d| ==>
      Nested(x[i-1],xp[i-1],x[i],xp[i])
    requires forall i:nat :: i < |d| ==>
      Minimizes(f,x[i],T[i]) && Minimizes(f,xp[i],Tp[i]) &&
      (b[i] as int)-bp[i] == Cost(f,x[i],T[i])-Cost(f,xp[i],Tp[i])
    ensures 0 <= Loss(d,b,bp,|d|) <= f(C)
  {
    forall i:nat | i < |d|
      ensures 0 <= (b[i] as int)-bp[i] <= f(C)
    {
      assert |x[i]| == |xp[i]|;
      DropBound(f,x[i],xp[i],C,T[i],Tp[i]);
    }
    forall i:nat | 0 < i < |d|
      ensures (b[i-1] as int)-bp[i-1] <= (b[i] as int)-bp[i]
    {
      Uncross(f,x[i-1],xp[i-1],x[i],xp[i],T[i-1],Tp[i-1],T[i],Tp[i]);
    }
    Transfer(d,b,bp,|d|,f(C));
  }

  // For any ordered caps whose increments cover the mandatory floors.
  lemma Feasible(d:seq<nat>,b:seq<nat>,m:seq<nat>,t:nat)
    requires t <= |d| == |b| == |m|
    requires forall i:nat {:trigger m[i]} :: i < t ==> (m[i] <= d[i] &&
      m[i] + (if i==0 then 0 else b[i-1]) <= b[i])
    ensures 0 <= G(d,b,t)
    ensures t>0 ==> (G(d,b,t) <= b[t-1] &&
      m[t-1] <= G(d,b,t)-G(d,b,t-1) <= d[t-1])
    decreases t
  {
    if t>0 {
      Feasible(d,b,m,t-1);
      assert m[t-1] + (if t==1 then 0 else b[t-2]) <= b[t-1];
      assert m[t-1] <= d[t-1];
    }
  }

  lemma Dominates(d:seq<nat>,b:seq<nat>,p:seq<nat>,t:nat)
    requires t <= |d| == |b| && |p| == |d|+1 && p[0]==0
    requires forall i:nat :: i<t ==> p[i+1] <= b[i] && p[i+1] <= p[i]+d[i]
    ensures p[t] <= G(d,b,t)
    decreases t
  {
    if t>0 {
      Dominates(d,b,p,t-1);
      assert p[t] <= b[t-1] && p[t] <= p[t-1]+d[t-1];
    }
  }
}
