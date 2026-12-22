// Assignment patterns of packed types (10.9): a packed structure with
// positional items, member keys and default: (10.9.2), and a packed array
// with positional items, index keys (for an ascending and a descending
// range) and default: (10.9.1); the value is a concatenation of the members
// or elements, the first one most significant (7.2.1, 7.4.1).
typedef struct packed { logic [3:0] a; logic [2:0] b; logic c; } ps_t;
module pattern_packed(input logic [3:0] x, input logic [2:0] y,
    output ps_t s0, s1, s2, output logic [3:0][1:0] d0, d1,
    output logic [0:3][1:0] u0, output logic [7:0] w);
  assign s0 = '{x, y, 1'b1};
  assign s1 = '{c: x[0], a: 4'ha, default: 0};
  assign s2 = '{default: y};
  assign d0 = '{x[3:2], 2'd1, 2'd2, x[1:0]};
  assign d1 = '{3: 2'd3, 0: y[1:0], default: 2'd0};
  assign u0 = '{3: 2'd3, 0: y[1:0], default: 2'd1};
  always_comb begin
    ps_t t;
    t = '{a: x + 4'd1, b: y, c: ^x};
    w = {t, 1'b0} >> 1;
  end
endmodule
