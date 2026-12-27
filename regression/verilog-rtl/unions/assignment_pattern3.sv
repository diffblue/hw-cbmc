module main(input logic [11:0] x);

  // The first member of a packed union is a packed struct with a nested
  // packed struct (1800-2023 7.2.1, 7.3.1).
  typedef struct packed { logic [1:0] a; logic [1:0] b; } inner_t;
  typedef struct packed { inner_t i; logic [3:0] m; inner_t j; } outer_t;
  typedef union packed {
    outer_t s;
    logic [2:0][3:0] arr;
    logic [11:0] v;
  } u_t;

  wire u_t u1 = '{ v: x };
  wire u_t u2 = '{ arr: '{ x[3:0], x[7:4], x[11:8] } };

  p0: assert property (u1.v == x);
  p1: assert property (u1.s.i.a == x[11:10] && u1.s.i.b == x[9:8]);
  p2: assert property (u1.s.m == x[7:4]);
  p3: assert property (u1.s.j.a == x[3:2] && u1.s.j.b == x[1:0]);
  p4: assert property (u1.arr[2] == x[11:8] && u1.arr[0] == x[3:0]);
  p5: assert property (u2.v == {x[3:0], x[7:4], x[11:8]});
  p6: assert property (u2.s.i.a == x[3:2] && u2.s.j.b == x[9:8]);

endmodule
