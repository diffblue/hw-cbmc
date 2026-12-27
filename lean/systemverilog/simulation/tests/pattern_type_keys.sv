// A key of an assignment pattern that names a type is a type key
// (A.6.7.1: a simple_type may be a ps_type_identifier, 10.9.1, 10.9.2); a
// member name is a member key, a constant expression an index key
package pk;
  typedef logic [3:0] q_t;
endpackage
module top;
  typedef logic [3:0] n_t;
  typedef logic [7:0] w_t;
  localparam int N = 1;
  typedef struct packed { n_t a; logic [3:0] b; w_t c; } s_t;
  typedef struct { int i; n_t x; } us_t;
  // a member with the name of a type: a member key
  typedef struct packed { logic [1:0] n_t; logic [3:0] d; } m_t;
  typedef union packed { w_t w; logic [7:0] v; } u_t;
  // constant evaluation
  localparam s_t P = '{default: 0, n_t: 4'h5};
  localparam n_t Q [3] = '{n_t: 4'h6, N: 4'h2};
  s_t s;
  us_t us;
  m_t m;
  u_t u;
  n_t arr [3];
  initial begin
    $display("%h %h %h %h", P, Q[0], Q[1], Q[2]);
    // the members of type n_t (a and b), then default
    s = '{default: 0, n_t: 4'h5, w_t: 8'h77};
    $display("%h", s);
    s = '{pk::q_t: 4'h9, default: 0};
    $display("%h", s);
    us = '{int: 7, n_t: 4'h9};
    $display("%0d %h", us.i, us.x);
    // a type key sets the elements of the type that an index key does not set
    arr = '{n_t: 4'h3, N: 4'h1};
    $display("%h %h %h", arr[0], arr[1], arr[2]);
    arr = '{default: 4'h1, n_t: 4'h4};
    $display("%h %h %h", arr[0], arr[1], arr[2]);
    m = '{n_t: 2'd1, default: 4'hf};
    $display("%h", m);
    u = '{w_t: 8'ha5};
    $display("%h", u);
  end
endmodule
