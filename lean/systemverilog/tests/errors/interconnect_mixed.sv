module sub(input [1:0] i);
endmodule
module m;
  interconnect w;
  wire v;
  sub s({w, v});
endmodule
