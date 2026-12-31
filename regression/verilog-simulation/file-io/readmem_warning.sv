// The messages of $readmemh for files that do not fit (1800-2017 21.4)
module main;
  int fd;
  logic [7:0] m [0:3] = '{0, 0, 0, 0};

  task put(string s);
    fd = $fopen("data_readmem_warning.out", "w");
    $fdisplay(fd, "%s", s);
    $fclose(fd);
  endtask

  task read;
    $readmemh("data_readmem_warning.out", m);
    $display("%h %h %h %h", m[0], m[1], m[2], m[3]);
  endtask

  initial begin
    put("1 2"); read();
    put("3 4 5 6 7"); read();
    put("@2 8 @9 1"); read();
    put("a b\nq c"); read();
    $readmemh("no_such_file.out", m);
    $display("done");
  end
endmodule
