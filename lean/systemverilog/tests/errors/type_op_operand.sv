module m;
  logic [3:0] a;
  initial if (type(a) == 4) $stop;
endmodule
