// Clause 8: objects, handles, constructors, methods, static members
package pkg;
  class Counter;
    static int instances = 0;
    static function int count(); return instances; endfunction
    int value = 10;
    local int hidden;
    function new(int start = 0);
      value = value + start;
      hidden = start * 2;
      instances++;
    endfunction
    function void inc(int by = 1); value += by; endfunction
    function int get(); return value; endfunction
    function int peek_hidden(); return hidden; endfunction
    task slow_inc();
      #5 value++;
    endtask
  endclass
endpackage

class Node;
  int data;
  Node next;
  function new(int d, Node n = null);
    data = d;
    next = n;
  endfunction
endclass

module m;
  import pkg::*;
  Counter a, b, c;
  Node head, p;
  int arr[3];
  Counter q[$];
  initial begin
    a = new;
    b = new(5);
    $display("%0d %0d %0d", a.get(), b.get(), b.peek_hidden());
    a.inc();
    a.inc(4);
    $display("%0d", a.value);
    $display("instances=%0d %0d", Counter::instances, Counter::count());
    // handles: assignment shares the object; == compares handles
    c = a;
    c.inc(100);
    $display("%0d %b %b", a.get(), c == a, b == a);
    c = null;
    $display("%b %b", c == null, a != null);
    // a task method with a delay
    fork a.slow_inc(); join_none
    #1 $display("t=%0t %0d", $time, a.get());
    #10 $display("t=%0t %0d", $time, a.get());
    // linked list
    head = null;
    for (int i = 0; i < 4; i++) head = new(i, head);
    for (p = head; p != null; p = p.next) $write("%0d ", p.data);
    $display("");
    // arrays and queues of handles, handle as a function argument
    q.push_back(a); q.push_back(b);
    foreach (q[i]) q[i].inc(1000);
    $display("%0d %0d", a.get(), b.get());
    // property initializer, then constructor body
    a = new(1);
    $display("%0d", a.get());
  end
endmodule
