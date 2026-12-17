`define ONE 1'b1
module m;
  logic a;
  initial a = `ONE + nosuch;
endmodule
