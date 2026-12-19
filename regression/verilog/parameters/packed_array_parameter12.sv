module main(input clk, input c);

  // A parameter of a packed array type is the vector of its bits
  // (1800-2017 7.4.1) as a case expression and as a case item
  // (1800-2017 12.5), as a cycle delay (1800-2017 16.7), and as an
  // operand of a four-valued && or ||.
  parameter logic [1:0][1:0] P = 4'h2;
  parameter logic [0:1][1:0] Q = 4'h3;

  logic [3:0] x;
  logic [1:0] k;

  initial x = 0;
  always_ff @(posedge clk) x <= x + 1;

  always_comb
    case(P)
      4'h1: k = 1;
      Q: k = 2;
      4'h2: k = 3;
      default: k = 0;
    endcase

  p1: assert property (@(posedge clk) k == 3);
  p2: assert property (@(posedge clk) x == 0 |-> ##P x == 2);
  p3: assert property (@(posedge clk) x == 0 |-> ##[1:P] x == 2);
  p4: assert property (@(posedge clk) x == 0 |-> ##Q x == 2);
  p5: assert property (@(posedge clk) x[c && P] == x[c]);
  p6: assert property (@(posedge clk) x[c || P] == x[1]);

endmodule
