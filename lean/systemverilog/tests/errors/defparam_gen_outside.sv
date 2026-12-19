// 23.10.1: a defparam in a generate block cannot target another
// instantiation of the block
module flop; parameter xyz = 0; endmodule
module m;
  genvar i;
  for (i = 0; i < 8; i = i + 1) begin : somename
    flop my_flop ();
    defparam somename[i+1].my_flop.xyz = i;
  end
endmodule
