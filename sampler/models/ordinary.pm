dtmc
module tickets
  phase : [0..4] init 0;
  u : [0..15] init 0;
  i : [0..3] init 0;
  done : bool init false;
  [] phase<4 & u<=7 -> 1/2:(phase'=phase+1)&(u'=2*u) + 1/2:(phase'=phase+1)&(u'=2*u+1);
  [] phase=4 & !done & i=0 & u<10 -> (done'=true);
  [] phase=4 & !done & i=0 & u>=10 -> (u'=u-10)&(i'=1);
  [] phase=4 & !done & i=1 & u<4 -> (done'=true);
  [] phase=4 & !done & i=1 & u>=4 -> (u'=u-4)&(i'=2);
  [] phase=4 & !done & i=2 & u<1 -> (done'=true);
  [] phase=4 & !done & i=2 & u>=1 -> (u'=u-1)&(i'=3);
  [] phase=4 & !done & i=3 & u<1 -> (done'=true);
  [] done -> true;
endmodule
