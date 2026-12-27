module sub(input [1:0] i);
endmodule
module m;
  interconnect [1:0] w;
  sub s(w + 1);
endmodule
