module m;
  logic [3:0] a, b;
  initial if (type(a) + type(b)) $stop;
endmodule
