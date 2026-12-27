module main(input clk, input [3:0] a, input [1:0] i);

  // An indexed part-select with a variable base of a variable that was
  // assigned a value with x bits in the same always_comb block
  // (1800-2017 11.5.1).  Only the known bits are checked.
  logic [7:0] v;
  logic [3:0] r;

  always_comb begin
    v = {a, 4'bx};
    r = v[i[0]*4 +: 4];
  end

  p0: assert property (@(posedge clk) i[0] -> r == a);
  p1: assert property (@(posedge clk) i[0] -> r == ~a);

endmodule
