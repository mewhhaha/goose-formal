import os;

fn announce(message: const u8[:]) {
    write_stdout(message);
    write_stderr("!\n");
}
