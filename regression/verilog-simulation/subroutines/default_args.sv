// Omitted arguments with defaults (13.5.3): the default of an output,
// inout or ref formal is the actual argument, evaluated in the scope of
// the subroutine declaration; a ref formal aliases it (13.5.2).
module default_args;
  int g, h, o, io;
  int arr [3];
  task automatic bump(ref int r = g, input int by = 1);
    r = r + by;
  endtask
  task automatic watch(ref int r = h);
    @(r) $display("%0t: watch sees %0d", $time, r);
  endtask
  task automatic outs(output int x = o, inout int y = io);
    x = 42;
    y = y * 2;
  endtask
  function automatic int twice(const ref int r = g);
    return 2 * r;
  endfunction
  initial begin
    g = 10;
    bump();
    $display("g = %0d", g);
    bump(.by(5));
    $display("g = %0d", g);
    bump(h, 3);
    $display("g = %0d, h = %0d", g, h);
    bump(arr[1], 7);
    $display("arr[1] = %0d", arr[1]);
    $display("twice() = %0d, twice(h) = %0d", twice(), twice(h));
    io = 4;
    outs();
    $display("o = %0d, io = %0d", o, io);
    outs(, h);
    $display("o = %0d, io = %0d, h = %0d", o, io, h);
    fork
      watch();
      #1 h = 99;
    join
  end
endmodule
