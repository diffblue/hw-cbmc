// Streaming concatenations (11.4.14): right-to-left streaming reverses the
// order of the slices (11.4.14.2), the last slice may be shorter; a value
// narrower than its target is left-aligned (zeros on the right).
module main(input logic [7:0] x, input logic [2:0] y);
  logic [7:0] o1, o2, o3, o4;
  logic [10:0] o5, o7;
  logic [15:0] o6;

  assign o1 = {<<{x}};
  assign o2 = {<<3{x}};
  assign o3 = {<<4{x}};
  assign o4 = {>>{x}};
  assign o5 = {<<2{x, y}};
  assign o6 = {<<{x}};
  assign o7 = {>>3{y, x}};

  wire [10:0] xy = {x, y};
  wire [7:0] rev = {x[0], x[1], x[2], x[3], x[4], x[5], x[6], x[7]};

  p0: assert final (o1 == rev);
  p1: assert final (o2 == {x[2:0], x[5:3], x[7:6]});
  p2: assert final (o3 == {x[3:0], x[7:4]});
  p3: assert final (o4 == x);
  p4: assert final (o5 == {xy[1:0], xy[3:2], xy[5:4], xy[7:6], xy[9:8], xy[10]});
  p5: assert final (o6 == {rev, 8'b0});
  p6: assert final (o7 == {y, x});
endmodule
