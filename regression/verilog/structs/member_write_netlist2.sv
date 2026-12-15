module main(input clk, input [1:0] a, input [2:0] d);

  // a member of a packed struct, written with a variable index
  struct packed {
    logic [3:0] x;
    logic [3:0] y;
  } p;

  // an array member with one element, at index 2; a write with another
  // index performs no operation
  struct { logic [2:0] m [2:2]; } r;

  // an array member, written with a constant index
  struct { logic [2:0] m [0:3]; } c;

  // an array member, written combinationally
  struct { logic [2:0] m [0:3]; } w;

  always @(posedge clk) begin
    p.x[a] <= d[0];
    r.m[a] <= d;
    c.m[1] <= d;
  end

  always @* begin
    w.m[0] = 0;
    w.m[1] = 0;
    w.m[2] = 0;
    w.m[3] = 0;
    w.m[a] = d;
  end

  // the previous write, and the previous values
  reg valid;
  reg [1:0] last_a;
  reg [2:0] last_d;
  reg [3:0] last_y;
  reg [2:0] last_r;

  initial valid = 0;

  always @(posedge clk) begin
    valid <= 1;
    last_a <= a;
    last_d <= d;
    last_y <= p.y;
    last_r <= r.m[2];
  end

  p0: assert property (valid -> p.x[last_a] == last_d[0] && p.y == last_y);
  p1: assert property (valid && last_a == 2 -> r.m[2] == last_d);
  p2: assert property (valid && last_a != 2 -> r.m[2] == last_r);
  p3: assert property (valid -> c.m[1] == last_d);
  p4: assert property (w.m[a] == d && (a != 0 -> w.m[0] == 0));

endmodule
