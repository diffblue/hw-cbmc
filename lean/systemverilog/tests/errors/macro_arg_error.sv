`define ID(x) (x)
module m;
  logic a;
  initial a = `ID(a + nosuch);
endmodule
