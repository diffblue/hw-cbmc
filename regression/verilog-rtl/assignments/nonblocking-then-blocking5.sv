module main(input clk, input c, input [3:0] a, b, input [1:0] i, j);

  // Variable indices in branches, and members of structs.  The updates of
  // the nonblocking assignments are done last (1800-2017 4.9.3, 10.4.2).
  typedef struct packed { logic [1:0] f; logic [1:0] g; } st;

  reg [3:0] x;
  reg [0:3] y;
  reg [3:0] m [3:0];
  st s, t [0:3];
  logic [3:0] l, k;

  always @(posedge clk) begin
    if(c)
      x[i] <= a[0];
    x = b;
    x[j] = a[1];
  end

  // the second nonblocking assignment wins if i == j
  always @(posedge clk) begin
    y[i +: 1] <= a[0];
    y[j] <= a[1];
    y[0:3] = b;
  end

  always @(posedge clk) begin
    if(c)
      m[i][1:0] <= a[1:0];
    else
      m[2] <= a;
    m[i] = b;
  end

  always @(posedge clk) begin
    if(c)
      s.f <= a[1:0];
    s = b;
    s.g[i[0]] = 0;
  end

  always @(posedge clk) begin
    t[i].f <= a[1:0];
    t[i] = b;
  end

  // four-valued
  always @(posedge clk) begin
    if(c)
      l <= 4'bx01z;
    l = 4'b1x0z;
  end

  // l, with the assignments in the order in which they take effect
  always @(posedge clk) begin
    k = 4'b1x0z;
    if(c)
      k = 4'bx01z;
  end

  p0: assert property (@(posedge clk) 1 |=>
    x[$past(i)] == $past(c ? a[0] : i == j ? a[1] : b[i]));
  p1: assert property (@(posedge clk) i != j |=> x[$past(j)] == $past(a[1]));
  p2: assert property (@(posedge clk) 1 |=> y[$past(j)] == $past(a[1]));
  p3: assert property (@(posedge clk) i != j |=> y[$past(i)] == $past(a[0]));
  p4: assert property (@(posedge clk) 1 |=>
    m[$past(i)] == $past(c ? {b[3:2], a[1:0]} : i == 2 ? a : b));
  p5: assert property (@(posedge clk) !c |=> m[2] == $past(a));
  p6: assert property (@(posedge clk) 1 |=>
    s.f == $past(c ? a[1:0] : b[3:2]) &&
    s.g == $past(b[1:0] & (i[0] ? 2'b01 : 2'b10)));
  p7: assert property (@(posedge clk) 1 |=>
    t[$past(i)] == $past({a[1:0], b[1:0]}));
  p8: assert property (@(posedge clk) 1 |=> l === k);

  // must be refuted
  p9: assert property (@(posedge clk) 1 |=> x[$past(j)] == $past(a[1]));
  p10: assert property (@(posedge clk) 1 |=> y[$past(i)] == $past(a[0]));
  p11: assert property (@(posedge clk) 1 |=> m[$past(i)] == $past(b));
  p12: assert property (@(posedge clk) 1 |=> s.f == $past(b[3:2]));

endmodule
