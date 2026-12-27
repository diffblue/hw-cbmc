module main;

  // assignments to arrays and structs that are not read do not matter
  typedef struct packed { int a, b; } S;

  function automatic int ignored(int n);
    int memo[8];
    S s;
    int i;
    ignored = 0;
    for(i = 0; i < n; i = i + 1) begin
      memo[i] = ignored;
      s.a = i;
      ignored = ignored + i;
    end
  endfunction

  localparam P0 = ignored(4);
  p0: assert final (P0 == 6);

  // x and z are kept when the right-hand side is widened
  function automatic logic [7:0] widened(logic [3:0] a);
    logic [7:0] v;
    v = 0;
    v[7:0] = a + 4'd1;
    widened = v;
  endfunction

  localparam P1 = widened(4'b1x00);
  p1: assert final (P1 === 8'bx);

  function automatic logic [7:0] widened_xor(logic [3:0] a);
    widened_xor[7:0] = a ^ 4'b0;
  endfunction

  localparam P2 = widened_xor(4'b1z0x);
  p2: assert final (P2 === 8'b00001x0x);

  // bit-selects of enum variables
  typedef enum logic [1:0] {A, B, C, D} E;

  function automatic E set_bit(E a);
    E e;
    e = a;
    e[1] = 1;
    set_bit = e;
  endfunction

  localparam E P3 = set_bit(B);
  p3: assert final (P3 == D);

endmodule
