module main;
  event e;

  initial begin
    // 1800-2017 15.5.1: nonblocking event trigger
    ->> e;
    ->> @(e) e;
    -> e;
  end
endmodule
