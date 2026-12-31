module top;
  reg [7:0] x, y = 'h100;
  reg signed [3:0] s;
  integer i;
  struct packed {logic [3:0] a, b;} p;
  logic [1:0][3:0] a;

  task check_task(input [7:0] a);
    assert (a == 0);
  endtask

  function [7:0] argument(input [7:0] a);
    return a == 0;
  endfunction

  function [7:0] result();
    return 'h100;
  endfunction

  initial begin
    reg [7:0] z = 'h100;

    // initializers
    assert (y == 0);
    assert (z == 0);

    // blocking assignments
    x = 'h100;
    assert (x == 0);
    x = 9'h1ff;
    assert (x == 8'hff);
    x += 1;
    assert (x == 0);
    x = #1 9'h101;
    assert (x == 1);

    // nonblocking assignments
    x <= 'h102;
    #1 assert (x == 2);

    // the sign bit
    s = 'hf;
    assert (s == -1);
    i = 32'hffffffff;
    assert (i == -1);

    // packed structs and arrays
    p = 'h100;
    assert (p == 0);
    a = 'h100;
    assert (a == 0);

    // arguments and return values
    check_task('h100);
    assert (argument('h100) == 1);
    assert (result() == 0);

    $display("done");
  end
endmodule
