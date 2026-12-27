// Automatic functions with recursion (13.4.2), tasks with output
// arguments and delays (13.3), loops (12.7).
module tb;
  function automatic int fact(int n);
    if (n <= 1) return 1;
    return n * fact(n - 1);
  endfunction

  function automatic int fib(int n);
    fib = n < 2 ? n : fib(n - 1) + fib(n - 2);
  endfunction

  task automatic delayed_sum(input int a, input int b, output int s);
    #5 s = a + b;
  endtask

  int r, i, total;
  int q[$];

  initial begin
    for (int k = 0; k <= 6; k++) $display("fact(%0d) = %0d", k, fact(k));
    $display("fib(15) = %0d", fib(15));
    delayed_sum(20, 22, r);
    $display("t=%0t delayed_sum = %0d", $time, r);
    total = 0;
    i = 0;
    while (1) begin
      i++;
      if (i % 2 == 0) continue;
      if (i > 9) break;
      total += i;
    end
    $display("sum of odd numbers below 10: %0d", total);
    do i--; while (i > 3);
    $display("i = %0d", i);
    foreach (q[j]) $display("never");
    q.push_back(3); q.push_back(4); q.push_front(2);
    foreach (q[j]) $display("q[%0d] = %0d", j, q[j]);
    $display("size %0d, sum %0d", q.size(), q.sum());
  end
endmodule
