// Assignments to members of tagged unions (7.3.2, 11.9): an assignment to
// a member of a union without a current member makes it the current one
module top;
  typedef struct { int a; shortint b; } s_t;
  typedef union tagged { int I; shortint S; s_t R; void N; } u_t;
  typedef union tagged packed { logic [7:0] A; logic [3:0] B; } p_t;
  typedef union tagged packed { p_t P; logic [1:0] C; } q_t;
  u_t v, w, n, k, d, arr[2], e, r;
  p_t p, p2, p3;
  q_t q;
  wire p_t net;
  u_t cont;
  assign net.B = 4'h9;
  assign cont.I = 77;

  function automatic void set(ref int x);
    x = x + 1;
  endfunction

  parameter u_t PU = tagged S (-3);
  parameter p_t PP = '{B: 6};

  initial begin
    v.I = 5;
    $display("%0d %p", v.I, v);
    v.I += 2;
    v.I++;
    $display("%0d", v.I);
    set(v.I);
    $display("%0d", v.I);
    w.R.b = 3;
    w.R.a = 4;
    $display("%p", w);
    v = tagged S (-1);
    v.S = 9;
    $display("%p", v);
    // the default value of the member is written
    r.I = 0;
    $display("%p", r);
    k = '{I: 3};
    $display("%p %0d", k, k.I);
    arr[1].S = 6;
    arr[2].S = 6;
    $display("%p %p", arr[0], arr[1]);
    e.S <= 11;
    #1 $display("%p", e);
    p.A = 8'h35;
    $display("%b %h", p, p.A);
    p.A[7:4] = 4'hc;
    $display("%b", p);
    p2 = '{B: 5};
    $display("%b %0d", p2, p2.B);
    force p3.B = 4'h7;
    $display("%0d", p3.B);
    q.P.B = 4'ha;
    $display("%b %h", q, q.P.B);
    $display("%h %0d", net.B, cont.I);
    $display("%p %b", PU, PP);
  end
endmodule
