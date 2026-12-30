// The static variables of a static function keep their values between
// calls (13.3.1, 13.3.2, 13.4.2): a call that synthesis skips with a
// covergroup (19.8) has a side effect if it writes a static variable that a
// later call can read.  Errors: 'cnt' reads its result variable (13.4.1)
// before it writes it; 'acc' adds to its result variable; the static local
// 'k' of the automatic function 'sum' is read before it is written.
// Without side effects: the automatic function 'cnt_auto' (fresh at each
// call), 'cnt' in a module declared automatic, and the static function
// 'inc', whose static local 'k' (with an initializer, executed once at
// time 0) and result variable are assigned before they are read.
module cov_result(input logic clk);
  function int cnt(); cnt++; endfunction
  covergroup cg with function sample(int v); coverpoint v; endgroup
  cg c = new;
  always @(posedge clk) c.sample(cnt());
endmodule

module cov_result_return(input logic clk, input logic [1:0] a);
  function int acc(logic [1:0] v); return acc + v; endfunction
  covergroup cg with function sample(int v); coverpoint v; endgroup
  cg c = new;
  always @(posedge clk) c.sample(acc(a));
endmodule

module cov_auto_static(input logic clk, input logic [1:0] a);
  function automatic int sum(logic [1:0] v); static int k; k += v; return k; endfunction
  covergroup cg with function sample(int v); coverpoint v; endgroup
  cg c = new;
  always @(posedge clk) c.sample(sum(a));
endmodule

module cov_auto(input logic clk);
  function automatic int cnt_auto(); cnt_auto++; endfunction
  covergroup cg with function sample(int v); coverpoint v; endgroup
  cg c = new;
  always @(posedge clk) c.sample(cnt_auto());
endmodule

module automatic cov_auto_module(input logic clk);
  function int cnt(); cnt++; endfunction
  covergroup cg with function sample(int v); coverpoint v; endgroup
  cg c = new;
  always @(posedge clk) c.sample(cnt());
endmodule

module cov_assigned(input logic clk, input logic [1:0] a);
  function int inc(logic [1:0] v);
    int k = 5;
    k = v + 1;
    inc = k;
    inc = inc + 1;
  endfunction
  covergroup cg with function sample(int v); coverpoint v; endgroup
  cg c = new;
  always @(posedge clk) c.sample(inc(a));
endmodule

module err_cover_static(input logic clk, input logic [1:0] a);
  cov_result u1(clk);
  cov_result_return u2(clk, a);
  cov_auto_static u3(clk, a);
  cov_auto u4(clk);
  cov_auto_module u5(clk);
  cov_assigned u6(clk, a);
endmodule
