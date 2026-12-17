module main(input clk, input [3:0] a, input [7:0] b);

  // Writes to members of a packed union that is an element of an unpacked
  // array that is a member of an unpacked struct, in a function, in a
  // task, and in a continuous assignment (1800-2017 7.3.1, 10.3, 13.3,
  // 13.4).
  typedef struct packed { logic [3:0] hi, lo; } s_t;
  typedef union packed { logic [7:0] w; s_t s; } u_t;
  typedef struct { u_t p [0:1]; } t_t;
  t_t m, k, n;

  function automatic t_t f(input [7:0] x, input [3:0] y);
    t_t r;
    r.p[0] = 0;
    r.p[1] = x;
    r.p[1].s.hi = y;
    return r;
  endfunction

  task automatic g(output t_t r, input [7:0] x, input [3:0] y);
    r.p[0] = 0;
    r.p[1] = x;
    r.p[1].s.lo = y;
  endtask

  always_comb begin
    m = f(b, a);
    g(k, b, a);
  end

  assign n.p[1].s.hi = a;

  p0: assert property (@(posedge clk) m.p[1].w == {a, b[3:0]});
  p1: assert property (@(posedge clk) k.p[1].w == {b[7:4], a});
  p2: assert property (@(posedge clk) n.p[1].w[7:4] == a);
  // the low bits keep the value of x
  p3: assert property (@(posedge clk) m.p[1].w[3:0] == a);

endmodule
