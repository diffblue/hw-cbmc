module main(input clk, input [2:0] d);

  // Variables of struct and union type, written with constant member names
  struct { logic [2:0] x; logic [3:0] y; } s;
  struct packed { logic [2:0] x; logic [3:0] y; } p;
  union packed { logic [2:0] x; logic [2:0] y; } u;

  initial begin
    s.x = 0;
    s.y = 5;
    p.x = 0;
    p.y = 6;
    u.x = 0;
  end

  always @(posedge clk) begin
    s.x <= d;
    p.x <= d;
    u.x <= d;
  end

  // refuted when d is not 0
  p0: assert property (s.x == 0);
  p1: assert property (p.x == 0);
  p2: assert property (u.x == 0);

endmodule
