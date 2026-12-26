module main(input clk, input [7:0] b, input [1:0] i);

  // Indexed part-selects with a variable base of a vector, and of a
  // vector that is a member of a packed struct, that was assigned earlier
  // in the same block (1800-2017 7.4.5, 11.5.1).
  logic [11:4] v;
  struct packed { logic [11:4] f; logic [3:0] g; } s;
  logic [3:0] r_plus, r_minus, r_member;

  always_comb begin
    v = b;
    r_plus = v[i + 4 +: 4];
    r_minus = v[i + 7 -: 4];
  end

  always_comb begin
    s.g = 0;
    s.f = b;
    r_member = s.f[i + 4 +: 4];
  end

  p0: assert property (@(posedge clk) r_plus == b[i +: 4]);
  p1: assert property (@(posedge clk) r_minus == b[i +: 4]);
  p2: assert property (@(posedge clk) r_member == b[i +: 4]);
  p3: assert property (@(posedge clk) r_plus == b[i + 4 +: 4]);

endmodule
