module sub #(parameter [1:0][3:0] Q = '1) (output [7:0] q, output [3:0] q1);
  assign q = Q;
  assign q1 = Q[1];
endmodule

module main(input clk);

  // A module parameter of a packed array type with two dimensions, with a
  // default and with overrides (1800-2017 6.20.2, 23.10.2).
  parameter [1:0][3:0] P = 8'h00;
  wire [7:0] q_default, q_override, q_passed;
  wire [3:0] q1_default, q1_override, q1_passed;

  sub u_default(.q(q_default), .q1(q1_default));
  sub #(.Q(8'h5a)) u_override(.q(q_override), .q1(q1_override));
  sub #(.Q(P)) u_passed(.q(q_passed), .q1(q1_passed));

  p0: assert property (@(posedge clk)
    q_default == 8'hff && q1_default == 4'hf);
  p1: assert property (@(posedge clk)
    q_override == 8'h5a && q1_override == 4'h5);
  p2: assert property (@(posedge clk)
    q_passed == 8'h00 && q1_passed == 4'h0);
  p3: assert property (@(posedge clk) q1_override == 4'ha);

endmodule
