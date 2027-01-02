// Nets that are unpacked arrays or structures (6.7.1): each element or
// member is resolved like a net of its own.
module leaf(output wire [1:0] q [2], input d);
  assign q[0] = {d, 1'bz};
endmodule

module main;
  logic a, b;
  typedef struct {logic x; logic [1:0] y;} s_t;

  wire u [2];
  assign u[0] = a;
  assign u[0] = b;
  assign u[1] = 1'bz;
  assign u[1] = b;

  wand wa [1:0];
  assign wa[1] = a;
  assign wa[1] = b;

  tri1 [1:0] t [3];
  assign t[1][0] = a;
  assign t[1][0] = b;

  wor [0:2] m [1:2][2:1];
  assign m[1][2] = {a, 2'b0z};
  assign m[1][2][2] = b;
  assign m[2] = '{3'b001, 3'b100};
  assign m[2][1][1] = a;

  wire s_t s;
  assign s.x = a;
  assign s.x = b;
  assign s.y = {a, b};
  assign s = '{x: 1'bz, y: {b, a}};

  wire [1:0] q [2];
  leaf l0(q, a);
  leaf l1(q, b);

  initial
    for(int i = 0; i < 4; i++) begin
      {a, b} = i;
      #1 $display("%b%b u=%b%b wa=%b%b t=%b %b m=%b %b %b %b s=%b %b q=%b %b",
        a, b, u[0], u[1], wa[1], wa[0], t[0], t[1],
        m[1][2], m[1][1], m[2][2], m[2][1], s.x, s.y, q[0], q[1]);
    end
endmodule
