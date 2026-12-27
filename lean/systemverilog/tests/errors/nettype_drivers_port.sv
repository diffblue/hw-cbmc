module src(output real o);
  assign o = 1.0;
endmodule
module m;
  nettype real rNet;
  rNet x = 0.5;
  src s(x);
endmodule
