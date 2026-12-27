module main(input [7:0] x);

  // Nested aggregates in a counterexample from the netlist
  typedef struct packed { logic [3:0] hi; logic [3:0] lo; } pair_t;
  typedef struct { logic [2:0] a; pair_t p; bit b; } us_t;
  typedef union packed { pair_t p; logic [7:0] w; } pu_t;
  typedef union { logic [3:0] n; logic [7:0] w; } uu_t;

  pu_t pu;
  uu_t uu;
  us_t st;
  pair_t arr [2:0];

  assign pu = x;
  assign uu.n = 4'b0110;
  assign st = '{ a: 3'd5, p: x, b: 1 };
  assign arr[0] = x;
  assign arr[1] = ~x;
  assign arr[2] = 8'h09;

  // refuted with x == 8'h3c
  p0: assert property (x != 8'h3c);

endmodule
