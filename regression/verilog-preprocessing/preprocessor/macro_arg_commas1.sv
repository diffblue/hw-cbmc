// Commas nested inside (), [] or {} within a single macro argument
// must not be counted as argument separators (IEEE 1800-2017 22.5.1).
// Reduced from LogikBench blocks/picorv32.
`define debug(debug_command) debug_command

module main;
  integer a, b;
  initial begin
    a = 1;
    b = 2;
    `debug($display("LD_RS2: %2d 0x%08x", a, b);)
  end
endmodule
