// `ref` and `const ref` arguments are aliases of the actual (13.5.2):
// writes are visible at once in both directions, also while a task with
// a ref argument is suspended.
module m;
  int x;
  int arr[4];
  typedef struct { int a; int b; } s_t;
  s_t st;
  s_t sts[2];
  int q[$];
  int dyn[];

  // the task sees the writes of other processes and they see its writes
  task automatic incr(ref int r, input int n);
    repeat (n) begin
      #2 r = r + 1;
      $display("t=%0t incr: r=%0d x=%0d", $time, r, x);
    end
  endtask
  // an event control on a const ref formal waits for the actual
  task automatic watch(const ref int r);
    @(r) $display("t=%0t watch: r=%0d", $time, r);
    wait (r == 200) $display("t=%0t watch: r=%0d again", $time, r);
  endtask
  function automatic void setref(ref int r, input int v);
    r = v;
    // the actual has the new value before the function returns
    $display("setref: x=%0d arr[2]=%0d st.b=%0d sts[1].a=%0d", x, arr[2], st.b, sts[1].a);
  endfunction
  function automatic int sum(const ref int a[4]);
    int s = 0;
    foreach (a[i]) s += a[i];
    return s;
  endfunction
  // a ref formal passed on as a ref actual
  function automatic void twice(ref int r);
    setref(r, r * 2);
  endfunction
  function automatic void push(ref int qq[$], input int v);
    qq.push_back(v);
    $display("push: q.size=%0d", q.size());
  endfunction
  // the actual and the formal are the same variable: a write through
  // one is read through the other
  function automatic int alias2(ref int r1, ref int r2);
    r1 = 5;
    return r2;
  endfunction

  int k;
  initial begin
    x = 0;
    fork
      incr(x, 3);
      begin #3 x = 100; $display("t=%0t outside: x=%0d", $time, x); end
      watch(x);
      begin #7 x = 200; end
    join
    $display("after: x=%0d", x);
    setref(x, 7);
    setref(arr[2], 9);
    setref(st.b, 11);
    setref(sts[1].a, 13);
    arr = '{1, 2, 3, 4};
    $display("sum=%0d", sum(arr));
    twice(arr[3]);
    $display("arr[3]=%0d", arr[3]);
    push(q, 3);
    push(q, 4);
    $display("q=%p", q);
    dyn = new[3];
    setref(dyn[1], 21);
    $display("dyn=%p", dyn);
    k = alias2(x, x);
    $display("alias2=%0d x=%0d", k, x);
  end
endmodule
