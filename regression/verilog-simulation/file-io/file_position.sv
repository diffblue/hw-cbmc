// Reading, positions, the end of a file and errors (1800-2017 21.3.4 - 21.3.8)
module main;
  int fd, r, c;
  string s, msg;
  bit [23:0] v;

  initial begin
    fd = $fopen("data_file_position.out", "w+");
    $fwrite(fd, "0123456789\nsecond line\n");
    $display("tell %0d", $ftell(fd));
    r = $fseek(fd, 3, 0);
    $display("seek %0d tell %0d", r, $ftell(fd));
    $display("getc %c", $fgetc(fd));
    r = $fseek(fd, 2, 1);
    $display("getc %c", $fgetc(fd));
    r = $fseek(fd, -5, 2);
    r = $fgets(s, fd);
    $display("gets %0d %s", r, s.substr(0, 3));
    $display("eof %0d", $feof(fd) != 0);
    c = $fgetc(fd);
    $display("getc %0d eof %0d", c, $feof(fd) != 0);

    // $ungetc, the last character first
    r = $rewind(fd);
    $display("rewind %0d eof %0d", r, $feof(fd) != 0);
    r = $ungetc("b", fd);
    r = $ungetc("a", fd);
    c = $fgetc(fd); $write("unget %c", c);
    c = $fgetc(fd); $write("%c", c);
    c = $fgetc(fd); $display("%c", c);

    // $fgets of an integral variable reads as many characters as fit
    r = $fgets(v, fd);
    $display("gets %0d %s", r, v);

    // overwrite in the middle, and write behind the end
    r = $fseek(fd, 5, 0);
    $fwrite(fd, "XY");
    $display("tell %0d", $ftell(fd));
    r = $fseek(fd, 26, 0);
    $fwrite(fd, "end");
    r = $rewind(fd);
    r = $fgets(s, fd);
    $write("line %s", s);
    r = $fgets(s, fd);
    for(int i = 0; i < 6; i++) $write("%0d ", $fgetc(fd));
    $display("");
    $fclose(fd);

    // the same in a file that is only written
    fd = $fopen("data_file_position.out", "w");
    $fwrite(fd, "abcdef");
    r = $fseek(fd, 1, 0);
    $fwrite(fd, "Z");
    r = $fseek(fd, 0, 2);
    $fwrite(fd, "g");
    $fclose(fd);
    fd = $fopen("data_file_position.out", "r");
    r = $fgets(s, fd);
    $display("only written %s", s);
    r = $fseek(fd, -3, 2);
    r = $fgets(s, fd);
    $display("last %s", s);
    r = $fseek(fd, -3, 0);
    $display("seek %0d error %0d", r, $ferror(fd, msg) != 0);
    // $ferror is about the most recent operation
    c = $fgetc(fd);
    $display("error %0d '%s'", $ferror(fd, msg), msg);
    // the file is not open for writing
    $fwrite(fd, "x");
    $display("write error %0d", $ferror(fd, msg) != 0);
    $fclose(fd);
    $display("closed %0d", $fgetc(fd));

    // no such file
    fd = $fopen("no/such/file", "r");
    r = $ferror(fd, msg);
    $display("open %0d errno %0d %s", fd, r, msg);
  end
endmodule
