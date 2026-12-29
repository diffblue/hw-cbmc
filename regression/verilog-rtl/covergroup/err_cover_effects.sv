// Synthesis skips the statements of covergroups (19.3, 19.7, 19.8); one
// whose skipped parts may have a side effect (an assignment, increment or
// decrement operator, a call of a subroutine or method, of a system
// function that is not known to be free of side effects, new) is an
// error, so that synthesis does not drop the side effect.
// get_coverage and get_inst_coverage with arguments write them (19.8).
// Parts that only read variables and constants give the warnings of
// covergroup.sv.
module cov_written(input logic clk);
  logic x = 0;
  covergroup cg; coverpoint x; endgroup
  cg c = new;
  int covered = 0, total = 0;
  always @(posedge clk) void'(c.get_inst_coverage(covered, total));
endmodule

module cov_type_written(input logic clk);
  logic x = 0;
  covergroup cg; coverpoint x; endgroup
  cg c = new;
  int covered = 0, total = 0;
  always @(posedge clk) void'(cg::get_coverage(covered, total));
endmodule

module cov_sample_call(input logic clk);
  int n = 0;
  function int next(); n = n + 1; return n; endfunction
  covergroup cg with function sample(int v); coverpoint v; endgroup
  cg c = new;
  always @(posedge clk) c.sample(next());
endmodule

module cov_new_incr(input logic clk);
  int n = 0;
  covergroup cg(int k); coverpoint k; endgroup
  cg c;
  always @(posedge clk) c = new(++n);
endmodule

module cov_init_incr(input logic clk);
  int n = 0;
  covergroup cg(int k); coverpoint k; endgroup
  cg c = new(n++);
endmodule

module cov_option_assign(input logic clk);
  logic x = 0;
  int w = 1;
  covergroup cg; coverpoint x; endgroup
  cg c = new;
  always @(posedge clk) c.option.weight = (w += 1);
endmodule

module cov_index_incr(input logic clk);
  logic x = 0;
  int i = 0;
  covergroup cg; coverpoint x; endgroup
  cg cs[2];
  always @(posedge clk) cs[i++].sample();
endmodule

module cov_random(input logic clk);
  covergroup cg with function sample(int v); coverpoint v; endgroup
  cg c = new;
  always @(posedge clk) c.sample($urandom);
endmodule

module cov_pure(input logic clk, input logic [1:0] a);
  covergroup cg(int k) with function sample(logic [1:0] v); coverpoint v; endgroup
  cg c = new(3);
  always @(posedge clk) begin
    c.sample(a + $bits(a));
    c.option.weight = a;
    void'(c.get_inst_coverage());
  end
endmodule

// a block-local covergroup instance, constructed with a side effect
module cov_local_init(input logic clk);
  int n = 0;
  function int next(); n = n + 1; return n; endfunction
  covergroup cg(int k); coverpoint k; endgroup
  always @(posedge clk) begin
    automatic cg c = new(next());
  end
endmodule

// the default value of an argument of sample() has a side effect: the
// construction of the covergroup is an error, since its sampling is skipped
module cov_sample_default(input logic clk);
  int n = 0;
  function int next(); n = n + 1; return n; endfunction
  covergroup cg with function sample(int a = next()); coverpoint a; endgroup
  cg c = new;
  always @(posedge clk) c.sample();
endmodule

// the same for a default value of an argument of the covergroup
module cov_new_default(input logic clk);
  int n = 0;
  function int next(); n = n + 1; return n; endfunction
  covergroup cg(int k = next()); coverpoint k; endgroup
  cg c;
  always @(posedge clk) c = new;
endmodule

// a coverpoint expression of a clocked covergroup has a side effect
module cov_point_call(input logic clk);
  int n = 0;
  function int next(); n = n + 1; return n; endfunction
  covergroup cg @(posedge clk); coverpoint next(); endgroup
  cg c = new;
endmodule

// a function with a static variable that it writes keeps state between
// calls (13.3.1)
module cov_static_local(input logic clk, input logic [1:0] a);
  function int count(logic [1:0] v); int k; k = k + v; return k; endfunction
  covergroup cg with function sample(int v); coverpoint v; endgroup
  cg c = new;
  always @(posedge clk) c.sample(count(a));
endmodule

// calls without side effects: an automatic function that writes only its
// local variables, a function that only reads, sampled value functions and
// $sformatf; a covergroup with such a coverpoint, guard and default
// argument, and a covergroup with an unused side effect that is never
// constructed
module cov_pure_calls(input logic clk, input logic [1:0] a);
  function automatic int twice(logic [1:0] v);
    int t;
    t = v;
    for (int i = 0; i < 1; i++) t += v;
    return t;
  endfunction
  function int plus1(logic [1:0] v); return v + 1; endfunction
  int n = 0;
  function int next(); n = n + 1; return n; endfunction
  covergroup cg(int k = plus1(a)) with function sample(int v = twice(a));
    coverpoint v iff (plus1(a) > 1);
    coverpoint twice(a);
  endgroup
  covergroup unused @(posedge clk); coverpoint next(); endgroup
  cg c = new;
  always @(posedge clk) begin
    c.sample(twice(a));
    c.sample($past(a));
    c.sample($rose(a[0]));
    c.option.comment = $sformatf("%0d", a);
  end
endmodule

// the default value of an argument of a called function has a side effect
// (13.5.3): in a coverpoint, and in an argument of sample()
module cov_func_default(input logic clk);
  int n = 0;
  function int next(); n = n + 1; return n; endfunction
  function int f(int x = next()); return x; endfunction
  covergroup cg @(posedge clk); coverpoint f(); endgroup
  cg c = new;
endmodule

module cov_func_default_sample(input logic clk);
  int n = 0;
  function int next(); n = n + 1; return n; endfunction
  function int f(int x = next()); return x; endfunction
  covergroup cg with function sample(int v); coverpoint v; endgroup
  cg c = new;
  always @(posedge clk) c.sample(f());
endmodule

// the iff guard of the clocking event is evaluated at each event
module cov_event_iff(input logic clk);
  int n = 0;
  function int next(); n = n + 1; return n; endfunction
  covergroup cg @(posedge clk iff next() > 0); coverpoint clk; endgroup
  cg c = new;
endmodule

// a construction in an array of covergroup handles (module level)
module cov_array_init(input logic clk);
  int n = 0;
  function int next(); n = n + 1; return n; endfunction
  covergroup cg(int z); coverpoint z; endgroup
  cg cs[2] = '{new(next()), new(1)};
endmodule

// a function called without parentheses (13.5.5)
module cov_no_parens(input logic clk);
  int n = 0;
  function int next(); n = n + 1; return n; endfunction
  covergroup cg @(posedge clk); coverpoint next; endgroup
  cg c = new;
endmodule

// a recursive function: its calls are nested too deeply for the analysis
module cov_recursive(input logic clk);
  function int rec(int x); return x == 0 ? 0 : rec(x - 1); endfunction
  covergroup cg with function sample(int v); coverpoint v; endgroup
  cg c = new;
  always @(posedge clk) c.sample(rec(3));
endmodule

// without side effects: built-in methods that only read (enum, string,
// queue), a static function whose local variable is assigned before it
// is read, and its own name read as the return variable
module cov_pure_builtins(input logic clk, input logic [1:0] a);
  typedef enum {A, B} e_t;
  e_t e = A;
  int q[$];
  string str = "ab";
  function int inc(int x); int t; t = x + 1; return t; endfunction
  function int same(int x); same = x; return same; endfunction
  covergroup cg with function sample(int v); coverpoint v; coverpoint q.size(); endgroup
  cg c = new;
  always @(posedge clk) begin
    c.sample(inc(a));
    c.sample(same(a));
    c.sample(e.next());
    c.sample(str.len());
    c.sample(q.sum());
  end
endmodule

// a construction in a structure with a covergroup handle
module cov_struct_init(input logic clk);
  int n = 0;
  function int next(); n = n + 1; return n; endfunction
  covergroup cg(int z); coverpoint z; endgroup
  typedef struct { cg h; int b; } s_t;
  s_t s = '{new(next()), 1};
endmodule

module err_cover_effects(input logic clk, input logic [1:0] a);
  cov_written u1(clk);
  cov_type_written u2(clk);
  cov_sample_call u3(clk);
  cov_new_incr u4(clk);
  cov_init_incr u5(clk);
  cov_option_assign u6(clk);
  cov_index_incr u7(clk);
  cov_random u8(clk);
  cov_pure u9(clk, a);
  cov_local_init u10(clk);
  cov_sample_default u11(clk);
  cov_new_default u12(clk);
  cov_point_call u13(clk);
  cov_static_local u14(clk, a);
  cov_pure_calls u15(clk, a);
  cov_func_default u16(clk);
  cov_func_default_sample u17(clk);
  cov_event_iff u18(clk);
  cov_array_init u19(clk);
  cov_no_parens u20(clk);
  cov_recursive u21(clk);
  cov_pure_builtins u22(clk, a);
  cov_struct_init u23(clk);
endmodule
