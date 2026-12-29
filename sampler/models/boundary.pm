dtmc
module tickets
  phase : [0..3] init 0;
  u : [0..7] init 0;
  i : [0..4] init 0;
  done : bool init false;
  [] phase<3 & u<=3 -> 1/2:(phase'=phase+1)&(u'=2*u) + 1/2:(phase'=phase+1)&(u'=2*u+1);
  [] phase=3 & !done & i=0 & u<3 -> (done'=true);
  [] phase=3 & !done & i=0 & u>=3 -> (u'=u-3)&(i'=1);
  [] phase=3 & !done & i=1 & u<3 -> (done'=true);
  [] phase=3 & !done & i=1 & u>=3 -> (u'=u-3)&(i'=2);
  [] phase=3 & !done & i=2 & u<2 -> (done'=true);
  [] phase=3 & !done & i=2 & u>=2 -> (u'=u-2)&(i'=3);
  [] phase=3 & !done & i=3 & u>=0 -> (u'=u-0)&(i'=4);
  [] done -> true;
endmodule
