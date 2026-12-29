dtmc
module tickets
  phase : [0..4] init 0;
  u : [0..15] init 0;
  i : [0..1] init 0;
  done : bool init false;
  [] phase<4 & u<=7 -> 1/2:(phase'=phase+1)&(u'=2*u) + 1/2:(phase'=phase+1)&(u'=2*u+1);
  [] phase=4 & !done & i=0 & u<4 -> (done'=true);
  [] phase=4 & !done & i=0 & u>=4 -> (u'=u-4)&(i'=1);
  [] phase=4 & !done & i=1 & u<12 -> (done'=true);
  [] done -> true;
endmodule
