module main(input clk, input [3:0] a);

  // Writes of a value with x to an element of an unpacked array and to a
  // member of a struct. The other element and member keep their value
  // (1800-2017 6.3.1, 7.2, 7.4).
  logic [3:0] v [0:1];
  struct { logic [3:0] x; logic [7:0] y; } w;

  always_comb begin
    v[0] = a;
    v[1] = 4'b1z0x;
    w.y = 0;
    w.x = 4'b1z0x;
  end

  p0: assert property (@(posedge clk) v[0] == a);
  p1: assert property (@(posedge clk) w.y == 0);
  p2: assert property (@(posedge clk) v[0] == 0);

endmodule
