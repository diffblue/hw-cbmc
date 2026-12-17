// Tasks, functions and named blocks are scopes of their own (6.21, 13.3,
// 13.4, 23.9): a module item declared after them may have the name of
// one of their variables.  Their static variables can be referenced
// hierarchically (23.6).
module top;
  task t(input integer d);
    integer k;
    k = d;
    $display("t %0d", k);
  endtask
  function integer f(input integer d);
    integer k;
    k = d + 1;
    return k;
  endfunction
  initial begin : b
    integer k;
    k = 3;
  end
  integer k;
  initial begin
    k = 7;
    t(1);
    $display("k %0d f %0d", k, f(4));
    #1 $display("t.k %0d f.k %0d b.k %0d top.t.k %0d k %0d", t.k, f.k, b.k, top.t.k, k);
  end
endmodule
