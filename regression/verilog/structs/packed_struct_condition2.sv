module main(input clk, input [7:0] b, d);

  // A nested packed struct with an enum as a condition is true if and only
  // if it is nonzero (1800-2017 7.2.1, 11.4.7, 12.4).
  typedef enum logic [1:0] { A, B, C } e_t;
  typedef struct packed { e_t e; logic [1:0] x; } inner_t;
  typedef struct packed { bit [1:0] p; inner_t i; logic [1:0] q; } s_t;

  function s_t f(input [7:0] value);
    return value;
  endfunction

  s_t v, w;
  assign v = b;
  assign w = d;

  // loop condition
  logic [3:0] iterations;
  always_comb begin
    s_t s;
    s = 8'h80;
    iterations = 0;
    for(int i = 0; s; i++) begin
      s = s >> 1;
      iterations = iterations + 1;
    end
  end

  // constant
  localparam Q = s_t'(8'h10) ? 5 : 6;

  // a single bit
  typedef struct packed { logic x; } bit_t;
  bit_t one_bit;
  assign one_bit = b[1];

  p0: assert property (@(posedge clk) (v -> w) == (b == 0 || d != 0));
  p1: assert property (@(posedge clk) (v <-> w) == ((b != 0) == (d != 0)));
  p2: assert property (@(posedge clk) (v && w) == (b != 0 && d != 0));
  p3: assert property (@(posedge clk) (v || w) == (b != 0 || d != 0));
  p4: assert property (@(posedge clk) !f(b) == (b == 0));
  p5: assert property (@(posedge clk) iterations == 8);
  p6: assert property (@(posedge clk) Q == 5);
  p7: assert property (@(posedge clk) !one_bit == !b[1]);

  // logical operators with an operand that is x
  p8: assert property (@(posedge clk) ((v || 1'bx) === 1'b1) == (b != 0));
  p9: assert property (@(posedge clk) ((v && 1'bx) === 1'b0) == (b == 0));

  // not just the least significant bit
  r0: assert property (@(posedge clk) (v -> w) == (!b[0] || d[0]));
  r1: assert property (@(posedge clk) (v && w) == (b[0] && d[0]));
  r2: assert property (@(posedge clk) !f(b) == !b[0]);
  r3: assert property (@(posedge clk) ((v || 1'bx) === 1'b1) == b[0]);

endmodule
