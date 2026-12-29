dtmc
module tickets
  phase : [0..5] init 0;
  u : [0..31] init 0;
  i : [0..4] init 0;
  done : bool init false;
  [] phase<5 & u<=15 -> 1/2:(phase'=phase+1)&(u'=2*u) + 1/2:(phase'=phase+1)&(u'=2*u+1);
  [] phase=5 & !done & i=0 & u<5 -> (done'=true);
  [] phase=5 & !done & i=0 & u>=5 -> (u'=u-5)&(i'=1);
  [] phase=5 & !done & i=1 & u>=0 -> (u'=u-0)&(i'=2);
  [] phase=5 & !done & i=2 & u<18 -> (done'=true);
  [] phase=5 & !done & i=2 & u>=18 -> (u'=u-18)&(i'=3);
  [] phase=5 & !done & i=3 & u<9 -> (done'=true);
  [] phase=5 & !done & i=3 & u>=9 -> (u'=u-9)&(i'=4);
  [] done -> true;
endmodule
