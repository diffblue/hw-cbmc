// The bits of a variable that an initial block assigns have their initial
// value also if the other bits of the variable are not initialized.
module main(input clk, input rst);

  // one register
  reg [7:0] r;
  initial begin r[1:0] = 2'b01; r[5:4] = 2'b10; end
  always @(posedge clk) r <= r;

  // a register whose value depends on all of its bits
  reg [3:0] s;
  initial s[2:1] = 2'b11;
  always @(posedge clk) s <= {s[2:0], s[3]};

  // an ascending range
  reg [0:3] a;
  initial a[0] = 1;
  always @(posedge clk) a <= a;

  // asynchronous reset
  reg [3:0] q;
  initial q[3:2] = 2'b10;
  always @(posedge clk or posedge rst)
    if(rst) q <= 4'b1001; else q <= q;

  // a packed struct
  struct packed { reg [1:0] x; reg [1:0] y; } t;
  initial t.x = 2'b10;
  always @(posedge clk) t <= t;

  // a variable that is not assigned elsewhere
  reg [3:0] c;
  initial c[1:0] = 2'b11;

  p0: assert property (@(posedge clk) r[1:0] == 2'b01 && r[5:4] == 2'b10);
  p1: assert property (@(posedge clk) a[0] == 1);
  p2: assert property (@(posedge clk) q[3:2] == 2'b10);
  p3: assert property (@(posedge clk) t.x == 2'b10);
  initial p4: assert property (@(posedge clk) s[2:1] == 2'b11);
  initial p5: assert property (@(posedge clk) ##1 s[3:2] == 2'b11);
  p6: assert property (@(posedge clk) c[1:0] == 2'b11);

  // the other bits are unconstrained
  n0: assert property (@(posedge clk) r[3:2] == 0);
  n1: assert property (@(posedge clk) r[7:6] == 0);
  n2: assert property (@(posedge clk) a[1:3] == 0);
  n3: assert property (@(posedge clk) q[1:0] == 1);
  n4: assert property (@(posedge clk) t.y == 0);
  initial n5: assert property (@(posedge clk) s[0] == 0);
  n6: assert property (@(posedge clk) c[3:2] == 0);

endmodule
