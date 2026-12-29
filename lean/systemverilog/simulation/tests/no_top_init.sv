// Without a module, the initializers are still run.
package p;
  function int f();
    $display("initializer of p::x");
    $fatal(1, "in the initializer");
    return 1;
  endfunction
  int x = f();
endpackage
