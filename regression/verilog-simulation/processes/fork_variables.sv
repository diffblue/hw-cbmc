// A process shares the automatic variables of the scopes in which it was
// forked.  They exist as long as it runs, also when the subroutine or
// block that declares them is left before (1800-2017 6.21, 9.3.2).

module main;

  // a function with arguments and a local variable (13.4.4)
  function automatic void f(int a, string s);
    int l = a + 1;
    fork
      begin
        #2 $display("f a=%0d l=%0d s=%s", a, l, s);
        l++;
        #2 $display("f l=%0d", l);
      end
    join_none
  endfunction

  task automatic t(int a);
    int l = a * 10;
    fork
      #1 l += 1;
      #3 $display("t a=%0d l=%0d", a, l);
    join_any
  endtask

  // the storage of other calls must not be reused meanwhile
  function automatic int other(int a, int b);
    int l = a - b;
    return l;
  endfunction

  class C;
    int v;
    function new(int v); this.v = v; endfunction
    function void run(C peer);
      int k = v * 2;
      fork
        #1 $display("C v=%0d k=%0d peer=%0d", v, k, peer.v);
      join_none
    endfunction
  endclass

  // nested: the inner process outlives the outer one
  task automatic nested(int a);
    fork
      begin
        automatic int b = a + 1;
        fork
          #5 $display("nested a=%0d b=%0d", a, b);
        join_none
      end
    join_none
  endtask

  // the event control of a nonblocking assignment (9.4.5)
  event e;
  int q;
  task automatic nb(int n);
    q <= repeat (n) @(e) 7;
  endtask

  C c1, c2;
  int sum;

  initial begin
    f(5, "five");
    f(6, "six");
    for (int i = 0; i < 8; i++) sum += other(i, 1);
    #10;

    t(3);
    for (int i = 0; i < 8; i++) sum += other(i, 1);
    #10;

    c1 = new(1);
    c2 = new(2);
    c1.run(c2);
    for (int i = 0; i < 8; i++) sum += other(i, 1);
    #10;

    nested(1);
    for (int i = 0; i < 8; i++) sum += other(i, 1);
    #10;

    // a variable per iteration
    for (int i = 0; i < 3; i++) begin
      automatic int k = i;
      fork
        #(k + 1) $display("k=%0d", k);
      join_none
    end
    #10;

    // the variables of the fork block itself
    fork
      automatic int m = 42;
      #2 $display("m=%0d", m);
    join_none
    for (int i = 0; i < 8; i++) sum += other(i, 1);
    #10;

    // left by disable
    begin : blk
      automatic int d = 9;
      fork
        #2 $display("d=%0d", d);
      join_none
      disable blk;
    end
    for (int i = 0; i < 8; i++) sum += other(i, 1);
    #10;

    nb(2);
    for (int i = 0; i < 8; i++) sum += other(i, 1);
    #1 -> e;
    #1 $display("q=%0d", q);
    -> e;
    #1 $display("q=%0d", q);
    $display("sum=%0d", sum);
  end

endmodule
