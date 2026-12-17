module sub1(input logic [0:1][3:0] i, output logic [7:0] o);
  assign o = i;
endmodule

module sub2(input logic [7:0] i, output logic [0:1][3:0] o);
  assign o = i;
endmodule

module main(input clk, input [7:0] a);

  // An assignment of a packed array to a packed array is an assignment of
  // the vectors of their bits (1800-2017 7.4.1): the leftmost element of
  // the source goes to the leftmost element of the target, whatever the
  // directions of the ranges are. The same holds for port connections.
  logic [1:0][3:0] v;
  logic [0:1][3:0] w1, w2;
  logic [1:0][3:0] w3, w4, w5;
  logic [1:0][3:0] ua [0:1];
  logic [0:1][3:0] ub [0:1];
  logic [7:0] o;
  logic [1:0] k;

  // also for the members of packed structs
  typedef struct packed { logic [1:0][3:0] m; } s1_t;
  typedef struct packed { logic [0:1][3:0] m; } s2_t;
  s1_t s1;
  s2_t s2;

  assign v = a;
  assign w1 = v;
  always_ff @(posedge clk) w2 <= v;
  sub1 i1(v, o);
  sub2 i2(a, w3);
  assign w4 = w1;
  assign ua[0] = a;
  assign ua[1] = ~a;
  assign ub = ua;
  assign s1 = a;
  assign s2 = s1;

  // 1800-2017 12.5: the case expression and the case items are compared
  // as vectors.
  always_comb
    case(w1)
      v: k = 1;
      8'h00: k = 3;
      default: k = 2;
    endcase

  function automatic logic [7:0] f(logic [0:1][3:0] x = 8'h12);
    return x;
  endfunction

  assign w5 = f();

  p1: assert property (@(posedge clk) w1 == a && w1[0] == a[7:4]);
  p2: assert property (@(posedge clk) ##1 w2 == $past(a));
  p3: assert property (@(posedge clk) o == a && w3 == a && w4 == a);
  p4: assert property (@(posedge clk) ub[0] == a && ub[1] == ~a);
  p5: assert property (@(posedge clk) ub[0][0] == a[7:4]);
  p6: assert property (@(posedge clk) k == 1);
  p7: assert property (@(posedge clk) w5 == 8'h12 && f(a) == a);
  p8: assert property (@(posedge clk) s2 == a && s2.m[0] == a[7:4]);
  p9: assert property (@(posedge clk) w1[1] == a[7:4]);

endmodule
