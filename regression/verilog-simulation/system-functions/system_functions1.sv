// System functions in expressions
module top;
  logic [7:3] descending;
  logic [0:5] ascending;
  int memory [8:1];
  logic [3:0] nibble;
  int i, sum;

  function automatic int twice(int x);
    return 2 * x;
  endfunction

  initial begin
    // array query functions, 1800-2017 20.7
    i = $left(descending);
    assert (i == 7);
    assert ($right(descending) == 3);
    assert ($low(ascending) == 0);
    assert ($high(ascending) == 5);
    assert ($increment(ascending) == -1);
    assert ($increment(descending) == 1);
    assert ($size(memory) == 8);
    assert ($left(memory) == 8);
    // 20.6.2
    assert ($bits(descending) == 5);
    assert ($bits(i) == 32);
    // the bits of the value, 20.8.1 and 20.9
    nibble = 4'b1010;
    i = $clog2(9);
    assert (i == 4);
    assert ($clog2(0) == 0);
    assert ($clog2(twice(8)) == 4);
    i = -1;
    assert ($countones(nibble) == 2);
    assert ($countones(i) == 32);
    assert (!$onehot(nibble));
    assert ($onehot(4'b0100));
    assert (!$onehot0(nibble));
    assert ($onehot0(4'b0000));
    i = $onehot(nibble) + 2 * $onehot0(nibble & 4'b0010);
    assert (i == 2);
    // 11.7
    i = $signed(nibble);
    assert (i == -6);
    assert ($signed(nibble) == -6);
    i = $signed(nibble) + $bits(nibble);
    assert (i == -2);
    // the control of loops
    sum = 0;
    for (i = $low(descending); i <= $high(descending); i = i + 1)
      sum = 10 * sum + i;
    assert (sum == 34567);
    // 20.3.1
    #5 i = $time;
    assert (i == 5);
    assert ($time == 5);
    // all of the assertions have been reached
    $display("done");
  end
endmodule
