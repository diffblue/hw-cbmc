// $fopen, $fclose and the output tasks (1800-2017 21.3.1, 21.3.2)
module main;
  int fd, mcd1, mcd2, c;
  string line, name = "data_file_write.out";
  logic [7:0] v = 8'h1x;

  task show;
    fd = $fopen(name, "r");
    while($fgets(line, fd) != 0)
      $write("> %s", line);
    $fclose(fd);
  endtask

  initial begin
    // a file descriptor has bit 31 set
    fd = $fopen(name, "w");
    $display("fd: %0d", fd[31]);
    $fdisplay(fd, "a=%0d", 10);
    $fwrite(fd, "b=%0h ", 8'hff);
    $fwriteb(fd, 4'd5);
    $fwriteo(fd, 6'd63);
    $fdisplayh(fd, 8'd171);
    $fdisplayb(fd, v);
    $fdisplay(fd);
    $fclose(fd);
    show();

    // append
    fd = $fopen(name, "a");
    $fdisplay(fd, "appended");
    $fclose(fd);
    show();

    // multichannel descriptors: bit 0 is the standard output
    mcd1 = $fopen(name);
    mcd2 = $fopen("data_file_write2.out");
    $display("mcd: %0d %0d", mcd1, mcd2);
    $fdisplay(mcd1 | mcd2 | 1, "to all");
    $fdisplay(mcd2, "to the second");
    $fclose(mcd1);
    // the channel is closed
    $fdisplay(mcd1 | mcd2, "after close");
    $fclose(mcd2);
    show();
    name = "data_file_write2.out";
    show();

    // the descriptor of a closed file is available again
    $display("mcd: %0d", $fopen(name));

    // a file name that is an integral value
    fd = $fopen("data_file_write.out", "w");
    $fdisplay(fd, "x");
    $fclose(fd);

    // the standard output
    $fdisplay(32'h8000_0001, "stdout");
    $fdisplay(1, "stdout");

    // bytes that are not characters
    fd = $fopen("data_file_write.out", "wb");
    for(int i = 0; i < 256; i++)
      $fwrite(fd, "%c", i);
    $fclose(fd);
    fd = $fopen("data_file_write.out", "rb");
    for(int i = 0; i < 256; i++) begin
      c = $fgetc(fd);
      if(c != i) $display("byte %0d: %0d", i, c);
    end
    $display("end: %0d", $fgetc(fd));
    $fclose(fd);
  end
endmodule
