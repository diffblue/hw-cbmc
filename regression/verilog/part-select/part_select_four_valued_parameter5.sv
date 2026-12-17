module sub #(parameter logic [7:0] Q = 0, parameter int I = 0)
  (output [3:0] high);

  // a part-select of a parameter that is overridden with a value with
  // x bits, in a localparam, in an assertion and in a continuous
  // assignment
  localparam logic [3:0] LOW = Q[3:0];
  assign high = Q[I +: 4];
  initial assert (LOW === 4'bx0x1);
  initial assert (Q[I -: 2] === 2'b0x);

endmodule

module main(input clk, input [1:0] i);

  // Part-selects of values with x and z bits (1800-2017 11.5.1) that are
  // themselves given by part-selects, and the use of their results.
  localparam logic [7:0] P = 8'b1010_x0z1;
  localparam logic signed [7:0] S = 8'sb1x10_0z01;

  // localparams that are given by a part-select
  localparam logic [3:0] LOW = P[3:0];
  localparam logic [3:0] MID = P[5:2];
  localparam logic [5:0] OUT = P[9:4];
  localparam HIGH = P[7:4];
  p0: assert property (@(posedge clk) LOW === 4'bx0z1 && MID === 4'b10x0);
  p1: assert property (@(posedge clk) OUT === 6'bxx1010 && HIGH == 10);

  // part-selects of these, and of a concatenation of part-selects
  p2: assert property (@(posedge clk) MID[2:1] === 2'b0x);
  p3: assert property (@(posedge clk)
    LOW[i[0] +: 2] === (i[0] ? 2'b0z : 2'bz1));
  wire [7:0] swapped = {P[3:0], P[7:4]};
  p4: assert property (@(posedge clk) {P[3:0], P[7:4]} === 8'bx0z1_1010);
  p5: assert property (@(posedge clk) swapped[3:0] == 4'b1010);

  // a part-select of a signed value is unsigned
  p6: assert property (@(posedge clk) S[7:4] === 4'b1x10);
  p7: assert property (@(posedge clk) {1'b0, S[7 -: 2]} === 3'b01x);
  p8: assert property (@(posedge clk) S[8:5] === 4'bx1x1);

  // operators that are applied to a part-select
  p9: assert property (@(posedge clk) (P[3:0] & 4'b0101) === 4'b0001);
  p10: assert property (@(posedge clk) (P[3:0] == 4'b0001) === 1'bx);
  p11: assert property (@(posedge clk) (P[7:4] + 1) == 11);
  p12: assert property (@(posedge clk)
    $isunknown(P[3:0]) && !$isunknown(P[7:4]));
  p13: assert property (@(posedge clk) P[3:0] ==? 4'b?0?1);

  // module parameters
  wire [3:0] high;
  sub #(.Q(8'b1010_x0x1), .I(4)) u(.high(high));
  p14: assert property (@(posedge clk) high == 4'b1010);

  // an x bit is not read as 0
  n0: assert property (@(posedge clk) LOW == 4'b0001);

endmodule
