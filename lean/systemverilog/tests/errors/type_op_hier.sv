module sub;
  logic [3:0] a;
endmodule
module m;
  sub s();
  var type(s.a) x;
endmodule
