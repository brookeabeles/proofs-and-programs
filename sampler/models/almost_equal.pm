dtmc
module tickets
  phase : [0..3] init 0;
  u : [0..7] init 0;
  i : [0..1] init 0;
  done : bool init false;
  [] phase<3 & u<=3 -> 1/2:(phase'=phase+1)&(u'=2*u) + 1/2:(phase'=phase+1)&(u'=2*u+1);
  [] phase=3 & !done & i=0 & u>=0 -> (u'=u-0)&(i'=1);
  [] phase=3 & !done & i=1 & u<8 -> (done'=true);
  [] done -> true;
endmodule
