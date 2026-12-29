dtmc
module tickets
  phase : [0..2] init 0;
  u : [0..3] init 0;
  i : [0..5] init 0;
  done : bool init false;
  [] phase<2 & u<=1 -> 1/2:(phase'=phase+1)&(u'=2*u) + 1/2:(phase'=phase+1)&(u'=2*u+1);
  [] phase=2 & !done & i=0 & u<1 -> (done'=true);
  [] phase=2 & !done & i=0 & u>=1 -> (u'=u-1)&(i'=1);
  [] phase=2 & !done & i=1 & u<1 -> (done'=true);
  [] phase=2 & !done & i=1 & u>=1 -> (u'=u-1)&(i'=2);
  [] phase=2 & !done & i=2 & u<1 -> (done'=true);
  [] phase=2 & !done & i=2 & u>=1 -> (u'=u-1)&(i'=3);
  [] phase=2 & !done & i=3 & u<1 -> (done'=true);
  [] phase=2 & !done & i=3 & u>=1 -> (u'=u-1)&(i'=4);
  [] phase=2 & !done & i=4 & u>=0 -> (u'=u-0)&(i'=5);
  [] done -> true;
endmodule
