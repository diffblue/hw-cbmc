module main(input clk, input [3:0] a, input [7:0] b);

  // Non-blocking assignments, in an always_ff block, to members of a
  // packed union that is an element of an unpacked array that is a member
  // of an unpacked struct (1800-2017 7.2, 7.3.1, 7.4, 10.4.2).
  typedef struct packed { logic [3:0] hi, lo; } s_t;
  typedef union packed { logic [7:0] w; s_t s; } u_t;
  typedef struct { u_t p [0:1]; logic z; } t_t;
  t_t m;
  logic [3:0] r;

  initial begin
    m.z = 0;
    m.p[0] = 0;
    m.p[1] = 8'h5a;
    r = 0;
  end

  always_ff @(posedge clk) begin
    m.p[1].s.hi <= a;
    m.p[0].w <= b;
    m.p[0].s.lo <= a;
    // the value before the clock edge
    r <= m.p[1].s.hi;
  end

  // the low half of m.p[1] is never written
  p0: assert property (@(posedge clk) m.p[1].s.lo == 4'ha);
  p1: assert property (@(posedge clk) ##1 m.p[1].s.hi == $past(a));
  p2: assert property (@(posedge clk) ##1 m.p[1].w == {$past(a), 4'ha});
  // the later write to s.lo replaces the low half of the write to w
  p3: assert property (@(posedge clk)
    ##1 m.p[0].w == {$past(b[7:4]), $past(a)});
  p4: assert property (@(posedge clk) ##1 r == $past(m.p[1].w[7:4]));
  // the high half of m.p[1] is written
  p5: assert property (@(posedge clk) m.p[1].s.hi == 4'h5);

endmodule
