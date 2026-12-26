module sub(input logic i, output logic o);
  assign o = i;
endmodule

module main(input clk, input [7:0] b);

  // In contrast to the use as a condition, assigning or casting a packed
  // struct, union or array to a single bit truncates, i.e., yields
  // the least significant bit (1800-2017 6.24.1, 10.7).
  typedef struct packed { logic [3:0] x, y; } s_t;
  typedef union packed { logic [7:0] w; s_t s; } u_t;
  typedef struct packed { logic x; } one_t;

  function bit f(input bit i);
    return i;
  endfunction

  s_t s;
  u_t u;
  logic [1:0][3:0] a;

  assign s = b;
  assign u = b;
  assign a = b;

  logic s_logic, u_logic, a_logic;
  bit s_bit;
  one_t s_one;
  wire s_port;

  assign s_logic = s;
  assign u_logic = u;
  assign a_logic = a;
  assign s_bit = s;
  assign s_one = s;
  sub sub_i(s, s_port);

  localparam bit P = s_t'(8'h10);

  p0: assert property (@(posedge clk) s_logic == b[0]);
  p1: assert property (@(posedge clk) u_logic == b[0]);
  p2: assert property (@(posedge clk) a_logic == b[0]);
  p3: assert property (@(posedge clk) s_bit == b[0]);
  p4: assert property (@(posedge clk) s_one == b[0]);
  p5: assert property (@(posedge clk) s_port == b[0]);
  p6: assert property (@(posedge clk) bit'(s) == b[0]);
  p7: assert property (@(posedge clk) f(s) == b[0]);
  p8: assert property (@(posedge clk) P == 0);

  // not the comparison with zero
  r0: assert property (@(posedge clk) s_logic == (b != 0));
  r1: assert property (@(posedge clk) bit'(s) == (b != 0));

endmodule
