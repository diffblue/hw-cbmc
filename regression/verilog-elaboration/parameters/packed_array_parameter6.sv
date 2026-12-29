package pkg;
  localparam logic [1:0][3:0] PP = 8'h12;
endpackage

// q is Q with its elements swapped, q1 is Q[1], and r0 is R[0]
module leaf #(
  parameter logic [1:0][3:0] Q = 8'h12,
  parameter bit [0:1][3:0] R = 8'h34)
  (output [7:0] q, output [3:0] q1, output [3:0] r0);
  localparam logic [1:0][3:0] QS = {Q[0], Q[1]};
  assign q = QS;
  assign q1 = Q[1];
  assign r0 = R[0];
endmodule

module mid #(parameter logic [1:0][3:0] M = '0)
  (output [7:0] q, output [3:0] q1, output [3:0] r0);
  leaf #(.Q(M), .R(M)) l(.q(q), .q1(q1), .r0(r0));
endmodule

module main(input clk);

  // Overrides of module parameters of packed array types
  // (1800-2017 23.10): ordered, by name, with defparam, through two
  // levels of the hierarchy, and with values of another type or size.
  localparam bit [1:0][3:0] P = 8'ha5;
  localparam logic [2:0][1:0][1:0] P3 = 12'h123;

  wire [7:0] q_ord, q_two, q_mid, q_def, q_def2, q_slice, q_small, q_big, q_pkg;
  wire [3:0] q1_ord, q1_two, q1_mid, q1_def, q1_def2, q1_slice, q1_small,
             q1_big, q1_pkg;
  wire [3:0] r0_ord, r0_two, r0_mid, r0_def, r0_def2, r0_slice, r0_small,
             r0_big, r0_pkg;

  leaf #(8'h5a) u_ord(.q(q_ord), .q1(q1_ord), .r0(r0_ord));
  leaf #(P, P) u_two(.q(q_two), .q1(q1_two), .r0(r0_two));
  mid #(.M(P)) u_mid(.q(q_mid), .q1(q1_mid), .r0(r0_mid));
  leaf u_def(.q(q_def), .q1(q1_def), .r0(r0_def));
  defparam u_def.Q = 8'h5a;
  leaf u_def2(.q(q_def2), .q1(q1_def2), .r0(r0_def2));
  defparam u_def2.Q = P;
  defparam u_def2.R = P;
  leaf #(.Q(P3[1:0])) u_slice(.q(q_slice), .q1(q1_slice), .r0(r0_slice));
  leaf #(.Q(4'hf)) u_small(.q(q_small), .q1(q1_small), .r0(r0_small));
  leaf #(.Q(P3)) u_big(.q(q_big), .q1(q1_big), .r0(r0_big));
  leaf #(.Q(pkg::PP), .R(pkg::PP)) u_pkg(.q(q_pkg), .q1(q1_pkg), .r0(r0_pkg));

  p1: assert property (@(posedge clk)
    q_ord == 8'ha5 && q1_ord == 4'h5 && r0_ord == 4'h3);

  // R has an ascending range, so R[0] is the most significant element
  p2: assert property (@(posedge clk)
    q_two == 8'h5a && q1_two == 4'ha && r0_two == 4'ha);
  p3: assert property (@(posedge clk)
    q_mid == 8'h5a && q1_mid == 4'ha && r0_mid == 4'ha);
  p4: assert property (@(posedge clk)
    q_def == 8'ha5 && q1_def == 4'h5 && r0_def == 4'h3);
  p5: assert property (@(posedge clk)
    q_def2 == 8'h5a && q1_def2 == 4'ha && r0_def2 == 4'ha);

  // P3[1:0] is 8'h23
  p6: assert property (@(posedge clk) q_slice == 8'h32 && q1_slice == 4'h2);

  // 4'hf is extended to 8'h0f, and 12'h123 is truncated to 8'h23
  p7: assert property (@(posedge clk) q_small == 8'hf0 && q1_small == 4'h0);
  p8: assert property (@(posedge clk) q_big == 8'h32 && q1_big == 4'h2);
  p9: assert property (@(posedge clk)
    q_pkg == 8'h21 && q1_pkg == 4'h1 && r0_pkg == 4'h1);
  p10: assert property (@(posedge clk) r0_two == 4'h5);

endmodule
