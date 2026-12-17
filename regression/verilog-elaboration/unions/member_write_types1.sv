module main(
  input clk,
  input [3:0] a,
  input [7:0] b,
  input signed [3:0] d,
  input c,
  input [1:0] i);

  // Writes to members of packed unions that are elements of an unpacked
  // array that is a member of an unpacked struct, or of an unpacked array
  // with a variable index. The members written are signed, of an enum
  // type, or a packed union (1800-2017 6.19, 7.2.1, 7.3.1). Single-bit
  // members are in member_write_single_bit1.
  typedef enum logic [3:0] { A = 1, B = 2, C = 9 } e_t;
  typedef struct packed { logic signed [3:0] hi; e_t lo; } s_t;
  typedef union packed { logic [7:0] w; s_t s; } v_t;
  typedef union packed { logic signed [7:0] w; v_t v; } u_t;
  typedef struct { u_t p [0:1]; logic z; } m_t;
  m_t m0, m1;
  logic signed [7:0] r0, r1;

  always_comb begin
    // signed
    m0.z = 0;
    m0.p[0] = b;
    m0.p[0].v.s.hi = d;
    r0 = m0.p[0].v.s.hi;
    r1 = m0.p[0].w;

    // enum, in a union in a union
    m1.z = 0;
    m1.p[1] = b;
    m1.p[1].v.s.lo = C;
  end

  // sign extension of the signed members
  p0: assert property (@(posedge clk) r0 == d);
  p1: assert property (@(posedge clk) r1 == {d, b[3:0]});
  p2: assert property (@(posedge clk) r1 < 0 == d < 0);
  p3: assert property (@(posedge clk) m1.p[1].w == {b[7:4], 4'd9});
  p4: assert property (@(posedge clk) m1.p[1].v.s.lo == C);
  p5: assert property (@(posedge clk) m1.p[1].v.s.lo == b[3:0]);

endmodule
