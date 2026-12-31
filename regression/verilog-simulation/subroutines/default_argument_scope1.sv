// Default arguments are evaluated at each call, in the scope that contains
// the declaration of the subroutine (1800-2017 13.5.3).
package p;
  int g = 5;
  function int h();
    return g + 1;
  endfunction
  function automatic int f(int x = g, int y = h());
    return x * 10 + y;
  endfunction
  function int s(int x = g);
    return x;
  endfunction
endpackage

module main;
  int g = 99, count = 0;
  int v = 1, w;

  function int next();
    count++;
    return count;
  endfunction

  function int n(int x = next());
    return x;
  endfunction

  function automatic int id(int x = v);
    return x;
  endfunction

  // sensitive to the v of the module, which only the default reads
  always_comb begin
    automatic int v = 100;
    w = id(0) + id();
  end

  initial begin
    automatic int g = 77;
    automatic int v = 200;
    $display("f %0d %0d %0d", p::f(), p::f(1), p::f(, 2));
    $display("s %0d", p::s());
    $display("n %0d %0d", n(), n());
    $display("id %0d", id());
    #1 $display("w %0d", w);
    main.v = 2;
    #1 $display("w %0d", w);
  end
endmodule
