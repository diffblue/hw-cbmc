// The index expressions in the targets of assignments are in the implicit
// sensitivity lists (IEEE 1800-2017 9.2.2.2.1, 9.4.2.2).

module top;
  typedef struct { int x; int b[0:2]; logic [7:0] y; } s_t;
  typedef struct { s_t a[0:2]; } t_t;

  int i, j, k;

  s_t a1[0:2], a2[0:2], a3[0:2], a4[0:2], a5[0:2], a6[0:2], a7[0:2];
  s_t a8[0:2], a9[0:2], a10[0:2];
  t_t s;
  int b4, n;

  task automatic out(output int o); o = 5; endtask
  function automatic void io(inout int o); o = o + 5; endfunction
  function automatic int set_x(int v); a10[i].x = v; return v; endfunction

  always_comb a1[i].x = 5;
  always_comb a2[i].b[j] = 5;
  always_comb s.a[i].y[k+:2] = 3;
  always_comb {a4[i].x, b4} = 64'h5_00000006;
  always_comb {>>{a5[i].x}} = 5;
  always_comb a6[i].x++;
  always_comb a7[i].x += 5;
  always_comb out(a8[i].x);
  always_comb io(a9[i].x);
  always_comb n = set_x(5);
  always_latch if (i != 1) a3[i].x = 5;

  s_t l1[0:2], l2[0:2];
  always @* l1[i].b[j] = 5;
  always @(*) l2[i].y[k-:2] <= 3;

  initial begin
    #1 i = 1; j = 2; k = 2;
    #1 i = 2;
    #1 j = 1; k = 4;
    #1
    $display("member:        %0d %0d %0d", a1[0].x, a1[1].x, a1[2].x);
    $display("two indices:   %p %p %p", a2[0].b, a2[1].b, a2[2].b);
    $display("part-select:   %b %b %b", s.a[0].y, s.a[1].y, s.a[2].y);
    $display("always_latch:  %0d %0d %0d", a3[0].x, a3[1].x, a3[2].x);
    $display("concatenation: %0d %0d %0d", a4[0].x, a4[1].x, a4[2].x);
    $display("streaming:     %0d %0d %0d", a5[0].x, a5[1].x, a5[2].x);
    $display("++:            %0d %0d %0d", a6[0].x, a6[1].x, a6[2].x);
    $display("+=:            %0d %0d %0d", a7[0].x, a7[1].x, a7[2].x);
    $display("output:        %0d %0d %0d", a8[0].x, a8[1].x, a8[2].x);
    $display("inout:         %0d %0d %0d", a9[0].x, a9[1].x, a9[2].x);
    $display("function:      %0d %0d %0d", a10[0].x, a10[1].x, a10[2].x);
    $display("@*:            %p %p %p", l1[0].b, l1[1].b, l1[2].b);
    $display("@(*):          %b %b %b", l2[0].y, l2[1].y, l2[2].y);
  end
endmodule
