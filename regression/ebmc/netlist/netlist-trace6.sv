module main(input clk);

  typedef struct {
    logic [2:0] x;
    logic y;
  } e_t;

  // an array of structs
  e_t q [0:1];

  // a struct with an array member and a struct member
  struct {
    logic [1:0] m [0:2];
    e_t e;
    logic [3:0] z;
  } n;

  // an unpacked union
  union {
    logic [2:0] x;
    logic [2:0] y;
  } u;

  initial begin
    q[0].x = 1;
    q[0].y = 0;
    q[1].x = 2;
    q[1].y = 1;
    n.m[0] = 1;
    n.m[1] = 2;
    n.m[2] = 3;
    n.e = '{ 4, 1 };
    n.z = 9;
    u.x = 5;
  end

  reg [1:0] c;
  initial c = 0;
  always @(posedge clk) c <= c + 1;

  // refuted
  p0: assert property (c != 1);

endmodule
